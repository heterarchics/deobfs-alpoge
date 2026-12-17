import Proofs.fiberwise_factorization_shift
import Proofs.separable_shift_specialization

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.analytic_shift_and_subalgebra
open integral_covering_and_lifting (step_function_structure_matrix_step_filtration_foundations leading_term_at_k)
open discriminant_fiber_algebra (denominator_2 order_gap_property quadratic_extension_data adjoin_element_of_sequence shift coeff_vec_monic interp_poly_degree)

private lemma subalgebra_smul_coeq_analytic_shift_and_subalgebra_2 {R : Type} [CommRing R] (S : Subalgebra R R⸨X⸩) (r : R) (y : S) :
    ((r • y : S) : R⸨X⸩) = r • (y : R⸨X⸩) := by
  ext n
  simp [Algebra.smul_def, HahnSeries.algebraMap_apply']

private lemma shift_eval_formula (pl : embedding_structure_sieve_bilinear_intersection_axioms) {R : Type} [CommRing R] {g m : ℕ} {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses)
    {p : ℕ → R} (hp : is_cone_point C p) (a : Fin m → R) : gen_element_of_index_schanuel_main_existence p (shift C m a) = p m + ∑ j, a j * p j := by
  obtain ⟨⟨χ, hχ⟩, hf, -⟩ := (pl R g C hC).2 p hp
  have hmem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hs : shift C m a = ((⟨C.f m, hmem m⟩ + ∑ j, a j • ⟨C.f j, hmem j⟩ : C.ring) : R⸨X⸩) := by
    simp only [shift, Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, subalgebra_smul_coeq_analytic_shift_and_subalgebra_2]
  rw [hs, ← hχ, map_add, map_sum]
  simp only [map_smul]
  simp only [hχ, hf, smul_eq_mul]

private lemma injective_iff_vandermonde_nonzero {n : ℕ} (x : Fin n → ℂ) : Function.Injective x ↔
    ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), (x q.1 - x q.2) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_ne_zero, Prod.forall]
  exact ⟨fun h a b hab => h.ne hab, fun h a b hab => by_contra fun kernel_nonzero => h a b kernel_nonzero hab⟩

private lemma exists_injective_shift_evaluation (e : core_hypotheses_bundle) (sp : conjecture_main_properties) {g n k : ℕ} {M : extended_curve_data ℂ g n} (hM : M.good_hypotheses)
    (hinj : Function.Injective M.val) (hg : 2 * g + 2 ≤ k) : ∃ a' : Fin (k + 1) → ℤ,
      Function.Injective fun i => gen_element_of_index_schanuel_main_existence (M.val i) (shift M.tostep_function_structure_matrix_step_filtration_foundations (k + 1) fun j => (a' j : ℂ)) := by
  let L : Fin n → Fin n → MvPolynomial (Fin (k + 1)) ℂ := fun i j =>
    MvPolynomial.C (M.val i (k + 1) - M.val j (k + 1)) +
      ∑ l : Fin (k + 1), MvPolynomial.C (M.val i l - M.val j l) * MvPolynomial.X l
  have hL : ∀ x i j, MvPolynomial.eval x (L i j) =
      (M.val i (k + 1) - M.val j (k + 1)) + ∑ l : Fin (k + 1), (M.val i l - M.val j l) * x l := by
    intro x i j
    simp [L]
  have complex_sign_to_zmod2 : ∀ (x : Fin (k + 1) → ℂ) i,
      gen_element_of_index_schanuel_main_existence (M.val i) (shift M.tostep_function_structure_matrix_step_filtration_foundations (k + 1) x) = M.val i (k + 1) + ∑ l, x l * M.val i l :=
    fun x i => shift_eval_formula e.points hM.1 (hM.2 i) x
  have kernel_nonzero : ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), L q.1 q.2 ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    rintro ⟨i, j⟩ hq house_zero_eq_zero_house_function_and_theta_polynomials
    have hij : i ≠ j := (Finset.mem_filter.1 hq).2
    have h0 : M.val i (k + 1) - M.val j (k + 1) = 0 := by
      have := hL 0 i j
      simp only [house_zero_eq_zero_house_function_and_theta_polynomials, map_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at this
      exact this.symm
    have hl : ∀ l : Fin (k + 1), M.val i l = M.val j l := by
      intro l
      have := hL (Pi.single l 1) i j
      simp only [house_zero_eq_zero_house_function_and_theta_polynomials, map_zero, h0, zero_add, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
      exact (sub_eq_zero.1 this.symm)
    have hp := (e.points ℂ g M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2
    obtain ⟨χ, hχ⟩ := (hp _ (hM.2 i)).1
    obtain ⟨χ', hχ'⟩ := (hp _ (hM.2 j)).1
    have hf := (hp _ (hM.2 i)).2.1
    have hf' := (hp _ (hM.2 j)).2.1
    have h_chi_eq_2 : χ = χ' := (sp g k M.tostep_function_structure_matrix_step_filtration_foundations hM.1 hg).1 χ χ' fun l y hy => by
      rw [hχ, hχ', hy, hf, hf']
      exact hl ⟨l, by omega⟩
    refine hij (hinj (funext fun l => ?_))
    have hmem : M.f l ∈ M.ring := Algebra.subset_adjoin ⟨l, rfl⟩
    rw [← hf, ← hf']
    exact (hχ ⟨_, hmem⟩).symm.trans ((congrArg (fun χ₀ => χ₀ ⟨_, hmem⟩) h_chi_eq_2).trans (hχ' ⟨_, hmem⟩))
  obtain ⟨a', ha'⟩ := discriminant_fiber_algebra.nonzero_mv_poly_has_integer_point kernel_nonzero
  refine ⟨a', (injective_iff_vandermonde_nonzero _).2 ?_⟩
  rw [MvPolynomial.eval_prod] at ha'
  convert ha' using 2 with q
  rw [hL, complex_sign_to_zmod2, complex_sign_to_zmod2, add_sub_add_comm, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)

theorem arithmetic_specialization_injectivity_discriminant_fiber_algebra : aux_prop := by
  intro e amf_construction relation_monotone_zero_level sp kernel_induced_distance g n k d R _ _ _ _ M hM hS hinj hg hd
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have existence_special_eigenvector : ∀ i (ρ : R →+* ℂ), is_cone_point (M.tostep_function_structure_matrix_step_filtration_foundations.map ρ) (ρ ∘ M.val i) ∧
      ∀ y, gen_element_of_index_schanuel_main_existence (ρ ∘ M.val i) (y.map ρ) = ρ (gen_element_of_index_schanuel_main_existence (M.val i) y) :=
    fun i ρ => ((e.points R g M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2 _ (hM.2 i)).2.2.2.2.1 ℂ ρ
  have hV : ∀ ρ : R →+* ℂ, (M.map ρ).good_hypotheses :=
    fun ρ => ⟨((e.lattice_reduction_axioms g R M.tostep_function_structure_matrix_step_filtration_foundations hM.1).2.2.2.2 ℂ ρ).1, fun i => (existence_special_eigenvector i ρ).1⟩
  have h_approx_cond_2 : ∀ (ρ : R →+* ℂ) (m : ℕ) (b : Fin m → ℤ),
      shift (M.map ρ).tostep_function_structure_matrix_step_filtration_foundations m (fun j => (b j : ℂ)) = (shift M.tostep_function_structure_matrix_step_filtration_foundations m fun j => (b j : R)).map ρ := by
    intro ρ m b
    show shift (M.tostep_function_structure_matrix_step_filtration_foundations.map ρ) m _ = _
    rw [← discriminant_fiber_algebra.shift_commutes_with_ring_map]
    simp only [map_intCast]
  have forall_symmetric_matrix : ∀ (ρ : R →+* ℂ) (m : ℕ) (b : Fin m → ℤ) i,
      gen_element_of_index_schanuel_main_existence ((M.map ρ).val i) (shift (M.map ρ).tostep_function_structure_matrix_step_filtration_foundations m (fun j => (b j : ℂ))) =
        ρ (gen_element_of_index_schanuel_main_existence (M.val i) (shift M.tostep_function_structure_matrix_step_filtration_foundations m fun j => (b j : R))) := by
    intro ρ m b i
    rw [h_approx_cond_2]
    exact (existence_special_eigenvector i ρ).2 _
  obtain ⟨ι, hι⟩ := discriminant_fiber_algebra.countable_domain_embeds_into_complex R
  have algebra_map_injective : Function.Injective (M.map ι).val := fun i j h => hinj (funext fun l => hι (congrFun h l))
  obtain ⟨a', ha'⟩ := exists_injective_shift_evaluation (k := k) e sp (hV ι) algebra_map_injective (by omega)
  obtain ⟨Q, h_log_height_nonneg_2, hQ⟩ := kernel_induced_distance g n k d (M.map ι) (fun j => (a' j : ℂ)) (hV ι) hg hd
  obtain ⟨a, ha⟩ := discriminant_fiber_algebra.nonzero_mv_poly_has_integer_point h_log_height_nonneg_2
  have height_bounds_all : ∀ ρ : R →+* ℂ, ∃ w : resolution_configuration_properties k d n,
      shift_pair_condition (M.map ρ) (fun j => (a j : ℂ)) (fun j => (a' j : ℂ)) w ∧
      (∀ v, shift_pair_condition (M.map ρ) (fun j => (a j : ℂ)) (fun j => (a' j : ℂ)) v → v = w) ∧
      ∀ i, (w.1.F (w.2 i).1).IsRoot (w.2 i).2 := by
    intro ρ
    obtain ⟨w, monotone_bound, h_pi_5, hw₁, hw₂, hw₃, hw⟩ := relation_monotone_zero_level g n k d Unit ⊤ (M.map ρ).cardinality_delta_norm_bounds (fun _ => M.map ρ) (fun _ j => (a j : ℂ))
      (fun _ j => (a' j : ℂ)) hk hg' hd (fun _ => ⟨hV ρ, rfl⟩) (fun _ => Algebra.mem_top)
      (fun _ => Algebra.mem_top) (fun _ => Algebra.mem_top)
    exact ⟨w (), ((hw ()).1 _).2 rfl, fun v frame_derivative_formula => ((hw ()).1 v).1 frame_derivative_formula, fun i => ((hw ()).2.2 i).1⟩
  obtain ⟨c, hc, H⟩ := e.disc_universal_over_ring g k d hk hd
  obtain ⟨φ, hφ, h_max_ideal_prop⟩ := e.lattice_reduction_axioms.existence_shifted_curve hM.1 hg' fun j => (a j : R)
  obtain ⟨f, hf, hfm⟩ := e.lattice_reduction_axioms.existence_shifted_curve hM.1 (hg'.trans k.le_succ) fun j => (a' j : R)
  obtain ⟨inverse_twelve_k_sq, D, hD⟩ := H R M.tostep_function_structure_matrix_step_filtration_foundations φ.1 f.1 hM.1 φ.2 f.2 h_max_ideal_prop hfm
  obtain ⟨hsep, h_sep_impl⟩ := discriminant_fiber_algebra.discriminant_characterizes_separability D d
  obtain ⟨Θ, hΘ⟩ := amf_construction k hk
  obtain ⟨T, hT⟩ : ∃ T : Fin n → R, T = fun i => gen_element_of_index_schanuel_main_existence (M.val i) (shift M.tostep_function_structure_matrix_step_filtration_foundations k fun j => (a j : R)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Fin n → R, Y = fun i => gen_element_of_index_schanuel_main_existence (M.val i) (shift M.tostep_function_structure_matrix_step_filtration_foundations (k + 1) fun j => (a' j : R)) :=
    ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : R, h = hsep * (∏ i, MvPolynomial.aeval (fun o : Option (configuration_type_transcendence_size_parameter_2 k) => o.elim (T i) inverse_twelve_k_sq) Θ) *
      (∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), (T q.1 - T q.2)) *
      ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), (Y q.1 - Y q.2) := ⟨_, rfl⟩
  have key : ∀ (ρ : R →+* ℂ) (u : resolution_configuration_properties k d n), shift_pair_condition (M.map ρ) (fun j => (a j : ℂ)) (fun j => (a' j : ℂ)) u →
      (ρ h ≠ 0 ↔ (pad_with_N u.1.2).Separable ∧ (∀ i, (u.1.F (u.2 i).1).Separable) ∧
        Function.Injective (fun i => (u.2 i).1) ∧ Function.Injective (fun i => (u.2 i).2)) := by
    intro ρ u hu
    have hfst : (fun i => (u.2 i).1) = fun i => ρ (T i) := funext fun i => by
      rw [hu.2 i, hT]
      exact forall_symmetric_matrix ρ k a i
    have hsnd : (fun i => (u.2 i).2) = fun i => ρ (Y i) := funext fun i => by
      rw [hu.2 i, hY]
      exact forall_symmetric_matrix ρ (k + 1) a' i
    obtain ⟨φ', hφ', h_update_witness⟩ := e.lattice_reduction_axioms.existence_shifted_curve (hV ρ).1 hg' fun j => (a j : ℂ)
    obtain ⟨f', hf', update_exists⟩ := e.lattice_reduction_axioms.existence_shifted_curve (hV ρ).1 (hg'.trans k.le_succ) fun j => (a' j : ℂ)
    have intertwining_structured_decomposition_partition_3 := hu.1 φ' f' hφ' hf'
    obtain ⟨v, frame_derivative_formula, h_valuation_bound_20, h_denominator_one⟩ := hD ρ φ' f' (by rw [hφ', h_approx_cond_2, hφ]) (by rw [hf', h_approx_cond_2, hf])
    have hA := e.subalgebra_genus_properties_2.1 g _ (hV ρ).1
    have h1 : u.1.1 = ρ ∘ inverse_twelve_k_sq :=
      ((e.disc_and_sep _ g k φ' f' hA hk h_update_witness update_exists).2.1.unique intertwining_structured_decomposition_partition_3.2.2.1 frame_derivative_formula.2.2.1).trans h_valuation_bound_20
    have h2 : pad_with_N u.1.2 = pad_with_N v.2 := (e.monic_discriminant _ g k φ' f' hA hk h_update_witness update_exists).1.unique
      ⟨coeff_vec_monic _, intertwining_structured_decomposition_partition_3.2.2.2⟩ ⟨coeff_vec_monic _, frame_derivative_formula.2.2.2⟩
    have hs : (pad_with_N u.1.2).Separable ↔ ρ hsep ≠ 0 := by
      rw [h2]
      exact h_sep_impl ρ c _ (Int.cast_ne_zero.2 hc) (coeff_vec_monic _) (interp_poly_degree _) h_denominator_one
    have hθ : (∀ i, (u.1.F (u.2 i).1).Separable) ↔
        ∏ i, ρ (MvPolynomial.aeval (fun o : Option (configuration_type_transcendence_size_parameter_2 k) => o.elim (T i) inverse_twelve_k_sq) Θ) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      refine forall_congr' fun i => ?_
      have aeval_rho_eq : ρ (MvPolynomial.aeval (fun o : Option (configuration_type_transcendence_size_parameter_2 k) => o.elim (T i) inverse_twelve_k_sq) Θ) =
          MvPolynomial.aeval (fun o : Option (configuration_type_transcendence_size_parameter_2 k) => o.elim (ρ (T i)) (ρ ∘ inverse_twelve_k_sq)) Θ := by
        refine (MvPolynomial.comp_aeval_apply _ ρ.toIntAlgHom Θ).trans (congrArg (MvPolynomial.aeval · Θ) ?_)
        funext o
        cases o <;> rfl
      rw [← hΘ d u.1 (u.2 i).1, congrFun hfst i, h1, aeval_rho_eq]
      simp
    rw [hfst, hsnd, injective_iff_vandermonde_nonzero, injective_iff_vandermonde_nonzero, hs, hθ, hh]
    simp only [map_mul, map_prod, map_sub, mul_ne_zero_iff, and_assoc]
  have dual_alg_hom : ι h ≠ 0 := by
    obtain ⟨w, hw, -, -⟩ := height_bounds_all ι
    have cone_satisfaction := (hQ (fun j => (a j : ℂ)) w ha hw).2.2 ⟨hS ℂ ι hι, algebra_map_injective⟩
    have hY' : (fun i => (w.2 i).2) = fun i =>
        gen_element_of_index_schanuel_main_existence ((M.map ι).val i) (shift (M.map ι).tostep_function_structure_matrix_step_filtration_foundations (k + 1) fun j => (a' j : ℂ)) :=
      funext fun i => by rw [hw.2 i]
    exact (key ι w hw).2 ⟨cone_satisfaction.1.2, fun i => (cone_satisfaction.2.1 i).2.1, cone_satisfaction.2.2, hY' ▸ ha'⟩
  refine ⟨a, a', h, fun h0 => dual_alg_hom (by rw [h0, map_zero]), fun ρ u hρ hu => ?_⟩
  obtain ⟨hs, hF, h1, h2⟩ := (key ρ u hu).1 hρ
  obtain ⟨w, -, hwu, bounded_integral_power_and_root⟩ := height_bounds_all ρ
  obtain rfl := hwu u hu
  obtain ⟨φ', hφ', h_update_witness⟩ := e.lattice_reduction_axioms.existence_shifted_curve (hV ρ).1 hg' fun j => (a j : ℂ)
  obtain ⟨f', hf', -⟩ := e.lattice_reduction_axioms.existence_shifted_curve (hV ρ).1 (hg'.trans k.le_succ) fun j => (a' j : ℂ)
  have intertwining_structured_decomposition_partition_3 := hu.1 φ' f' hφ' hf'
  have hA := e.subalgebra_genus_properties_2.1 g _ (hV ρ).1
  exact ⟨⟨(e.conclusion_f_2 _ g k d φ' f' u.1 hA hk intertwining_structured_decomposition_partition_3).2.1 hs, fun i => ⟨mem_univ _, hF i, bounded_integral_power_and_root i⟩, h1⟩, h2⟩

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.analytic_shift_and_subalgebra
