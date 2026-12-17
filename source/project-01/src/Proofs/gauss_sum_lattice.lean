import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.lift_exponential_property
import Proofs.integral_lattice_valuation
import Proofs.gauss_sum_quadratic_forms
import Proofs.standard_etale_chart
import Proofs.eigenvalue_quotient_action
import Proofs.theta_nonzero_density

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

def prod_map_scalar_id {n : Type} (k : ℤ) : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n := LinearMap.prodMap .id ((k : ℚ) • .id)

theorem has_sum_congr_analytic_bounds_quadratic_forms {α : Type} {f f' : α → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ b, f' b = f b) : HasSum f' a :=
  (funext e : f' = f) ▸ h

theorem hasSum_prod_of_hasSum {α : Type} {l : ℕ} {a : Fin l → α → ℂ} {s : Fin l → ℂ} (h : ∀ j, HasSum (a j) (s j)) :
    HasSum (fun f : Fin l → α => ∏ j, a j (f j)) (∏ j, s j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have k := ih fun j => h j.succ
    rw [← (Fin.consEquiv fun _ => α).hasSum_iff, Fin.prod_univ_succ]
    have u := summable_mul_of_summable_norm (h 0).summable.norm k.summable.norm
    have := (h 0).mul k u
    refine has_sum_congr_analytic_bounds_quadratic_forms this fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

theorem hasSum_gauss_sum_per_shift {g r : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (k : ℤ) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) :
    HasSum (fun f : Fin g → ℤ => ex (k / r ^ 2) ^ (∑ i, (b.1 i + 2 * r * f i) * b.2 i : ℤ) *
      ex ((∑ i, ∑ i', ((r * f i + b.1 i) * (r * f i' + b.1 i') : ℤ) * Ω i i') / r ^ 2)) (relation_data_fast_growing_bounds_algebraic Ω (replace_form (prod_map_scalar_id k (project_to_tail b)))) := by
  obtain ⟨c, c₀, hc⟩ := posdef_lower_bound_complex_exponential_fundamentals h.2
  have r₀ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have s := Summable.of_norm_bounded (summable_gaussian_decay.mul_left _) fun l => gaussian_quadratic_form_bound (Ω := Ω)
    (Y := Ω.map Complex.im) (half_pos c₀) (fun x => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc x)
    (fun i j => by simpa using (half_pos c₀).le) (z := affine_transform Ω (replace_form (prod_map_scalar_id k (project_to_tail b))))
    (fun i => (Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ i)) l
  refine has_sum_congr_analytic_bounds_quadratic_forms (s.hasSum.mul_left (ex (cast_to_complex (replace_form (prod_map_scalar_id k (project_to_tail b))).1 ⬝ᵥ affine_transform Ω (replace_form (prod_map_scalar_id k (project_to_tail b)))))) fun f => ?_
  have p : ∀ (t : ℂ) (k : ℤ), ex t ^ k = ex (k * t) := fun t k => by
    rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]
  rw [p, ← complex_exp_add_complex_exponential_fundamentals, ← complex_exp_add_complex_exponential_fundamentals]
  congr 1
  have e₁ : cast_to_complex (replace_form (prod_map_scalar_id k (project_to_tail b))).1 = (r : ℂ)⁻¹ • fun i => (b.1 i : ℂ) := funext fun i => by
    simp [cast_to_complex, replace_form, project_to_tail, prod_map_scalar_id, div_eq_inv_mul, mul_assoc]
  have e₂ : cast_to_complex (replace_form (prod_map_scalar_id k (project_to_tail b))).2 = (k * (r : ℂ)⁻¹) • fun i => (b.2 i : ℂ) := funext fun i => by
    simp [cast_to_complex, replace_form, project_to_tail, prod_map_scalar_id, div_eq_inv_mul, mul_assoc]
  have e₃ : (∑ i, ∑ i', ((r * f i + b.1 i) * (r * f i' + b.1 i') : ℤ) * Ω i i') =
      ((r : ℂ) • (fun i => (f i : ℂ)) + fun i => (b.1 i : ℂ)) ⬝ᵥ Ω *ᵥ
        ((r : ℂ) • (fun i => (f i : ℂ)) + fun i => (b.1 i : ℂ)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    push_cast
    ring
  have e₄ : ((∑ i, (b.1 i + 2 * r * f i) * b.2 i : ℤ) : ℂ) =
      ((fun i => (b.1 i : ℂ)) + (2 * r : ℂ) • fun i => (f i : ℂ)) ⬝ᵥ fun i => (b.2 i : ℂ) := by
    simp [dotProduct]
  rw [affine_transform, e₁, e₂, e₃, e₄]
  generalize (fun i => (b.1 i : ℂ)) = u
  generalize (fun i => (b.2 i : ℂ)) = v
  generalize (fun i => (f i : ℂ)) = w
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    symmetric_matrix_dot_product_comm_complex_exponential_fundamentals h.1 u w, two_smul]
  field_simp
  ring

theorem hasSum_matrix_gauss_product {g r l : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (k : ℤ) (m : Fin l → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) :
    HasSum (fun M : Fin g → Fin g → ℤ => row m (ex (k / r ^ 2)) M * ex ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2))
      (∏ j, relation_data_fast_growing_bounds_algebraic Ω (replace_form (prod_map_scalar_id k (project_to_tail (m j))))) := by
  refine has_sum_congr_analytic_bounds_quadratic_forms ((hasSum_prod_of_hasSum fun j => hasSum_gauss_sum_per_shift z h k (m j)).tsum_fiberwise (quadratic_form_entry m)) fun M => ?_
  have e : quadratic_form_entry m ⁻¹' {M} = ↑{f ∈ Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g =>
      Finset.Icc (-∑ i, M i i) (∑ i, M i i) | quadratic_form_entry m f = M} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_filter, Set.mem_ofPred_eq, iff_and_self,
      Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le]
    rintro rfl j i
    have a : (r * f j i + (m j).1 i) * (r * f j i + (m j).1 i) ≤ ∑ i, quadratic_form_entry m f i i :=
      (Finset.single_le_sum (f := fun j => (r * f j i + (m j).1 i) * (r * f j i + (m j).1 i))
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => quadratic_form_entry m f i i)
        (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
    refine le_trans ?_ ((Int.le_self_sq |r * f j i + (m j).1 i|).trans (by rwa [sq_abs, sq]))
    have c : (((m j).1 i : ℕ) : ℤ) < r := by exact_mod_cast ((m j).1 i).2
    have c' : (0 : ℤ) ≤ ((m j).1 i : ℕ) := by positivity
    rcases le_or_gt 0 (f j i) with d | d
    · rw [abs_of_nonneg d]
      refine le_trans ?_ (le_abs_self _)
      nlinarith
    · rw [abs_of_neg d]
      refine le_trans ?_ (neg_le_abs _)
      nlinarith
  have t : ∀ (F : (Fin l → Fin g → ℤ) → ℂ) {S : Set _} {T : Finset _},
      S = T → ∑' b : S, F b.1 = ∑ b ∈ T, F b := by
    rintro F _ T rfl
    exact T.tsum_subtype' F
  refine Eq.trans ?_ (t (fun f => ∏ j, (ex (k / r ^ 2) ^ (∑ i, ((m j).1 i + 2 * r * f j i) * (m j).2 i : ℤ) *
    ex ((∑ i, ∑ i', ((r * f j i + (m j).1 i) * (r * f j i' + (m j).1 i') : ℤ) * Ω i i') / r ^ 2))) e).symm
  rw [row, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f q => ?_
  rw [← (Finset.mem_filter.1 q).2, Finset.prod_mul_distrib, ← complex_exp_finset_sum, ← Finset.sum_div]
  congr 1
  · generalize (Finset.univ : Finset (Fin l)) = S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S n ih => rw [Finset.sum_insert n, Finset.prod_insert n, zpow_add₀ (complex_exp_ne_zero_complex_exponential_fundamentals _), ih]
  · congr 2
    simp only [quadratic_form_entry, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin l)))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem gauss_sum_divergence_bound {g r : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (k : ℤ) (c : ℂ) (D : ℕ) :
    bezout_coprime_data (ex (k / r ^ 2)) D ⊤ fun b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r => relation_data_fast_growing_bounds_algebraic Ω (replace_form (prod_map_scalar_id k (project_to_tail b))) / c := fun l _ x a => by
  have H : HasSum (fun M : Fin g → Fin g → ℤ => (∑ m, x m * row m (ex (k / r ^ 2)) M) *
      ex ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2)) (∑ m, x m * ∏ j, relation_data_fast_growing_bounds_algebraic Ω (replace_form (prod_map_scalar_id k (project_to_tail (m j))))) := by
    simpa only [Finset.sum_mul, mul_assoc] using
      hasSum_sum (s := Finset.univ) fun m _ => (hasSum_matrix_gauss_product z h k m).mul_left (x m)
  have := H.unique (by simpa only [a _ le_top, zero_mul] using hasSum_zero)
  simp only [Finset.prod_div_distrib, ← mul_div_assoc, ← Finset.sum_div, this, zero_div]

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem exists_representative_mod_lattice (z : r ≠ 0) {a : pair_of_rational_vectors (Fin g)} (h : r • a ∈ growth_condition_transcendence_degree_bounds_6 _) :
    ∃ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r, a - project_to_tail b ∈ growth_condition_transcendence_degree_bounds_6 _ := by
  have := NeZero.mk z
  obtain ⟨l, e⟩ := integral_lattice_valuation.membership_via_pair_embedding.1 h
  obtain ⟨b, hb⟩ := approximation_hypotheses_valuation_definitions.subgroup_map (m := r) l
  obtain ⟨l', e'⟩ := hb 0
  rw [show approximation_hypotheses_valuation_definitions.up (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) = 0 from rfl, zero_add, zero_add] at e'
  have poly_f : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine ⟨b, integral_lattice_valuation.membership_via_pair_embedding.2 ⟨l', Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩⟩
  · have := congrFun (congrArg Prod.fst e) i
    simp [e', approximation_hypotheses_valuation_definitions.up] at this
    simp only [project_to_tail, Prod.fst_sub, Pi.sub_apply]
    field_simp
    linarith
  · have := congrFun (congrArg Prod.snd e) i
    simp [e', approximation_hypotheses_valuation_definitions.up] at this
    simp only [project_to_tail, Prod.snd_sub, Pi.sub_apply]
    field_simp
    linarith

theorem smul_lift_in_lattice (z : r ≠ 0) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) : r • project_to_tail b ∈ growth_condition_transcendence_degree_bounds_6 _ := by
  have poly_f : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine integral_lattice_valuation.membership_via_pair_embedding.2 ⟨approximation_hypotheses_valuation_definitions.up b, ?_⟩
  ext i <;> simp [project_to_tail, approximation_hypotheses_valuation_definitions.up] <;> field_simp

theorem shift_minus_identity_in_lattice {k t : ℤ} {n : ℕ} (h : k = 1 + n * t) {a : pair_of_rational_vectors (Fin g)} (ha : n • a ∈ growth_condition_transcendence_degree_bounds_6 _) :
    prod_map_scalar_id k a - a ∈ growth_condition_transcendence_degree_bounds_6 _ := by
  obtain ⟨l, e⟩ := integral_lattice_valuation.membership_via_pair_embedding.1 ha
  refine integral_lattice_valuation.membership_via_pair_embedding.2 ⟨(0, t • l.2), Prod.ext (funext fun i => by simp [prod_map_scalar_id]) (funext fun i => ?_)⟩
  have := congrFun (congrArg Prod.snd e) i
  simp at this
  simp [prod_map_scalar_id, h, ← this]
  ring

theorem shift_preserves_lattice_analytic_bounds_quadratic_forms (k : ℤ) {a : pair_of_rational_vectors (Fin g)} (ha : a ∈ growth_condition_transcendence_degree_bounds_6 _) : prod_map_scalar_id k a ∈ growth_condition_transcendence_degree_bounds_6 _ := by
  have := add_mem (shift_minus_identity_in_lattice (k := k) (n := 1) (t := k - 1) (by simp) (by simpa)) ha
  rwa [sub_add_cancel] at this

theorem shift_bilinear_form_scaling (k : ℤ) (a b : pair_of_rational_vectors (Fin g)) : cross_term_matrix (prod_map_scalar_id k a) (prod_map_scalar_id k b) = k * cross_term_matrix a b := by
  simp [cross_term_matrix, prod_map_scalar_id, mul_sub]

theorem product_bilinear_form_integer {a b : pair_of_rational_vectors (Fin g)} {m n : ℕ} (ha : m • a ∈ growth_condition_transcendence_degree_bounds_6 _) (hb : n • b ∈ growth_condition_transcendence_degree_bounds_6 _) :
    ∃ s : ℤ, m * n * cross_term_matrix a b = s := by
  obtain ⟨s, -, e, -⟩ := integral_lattice_valuation.integral_pair_integer_invariant ha hb
  refine ⟨s, ?_⟩
  rw [← e]
  simp only [cross_term_matrix, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem exists_shift_nonvanishing_theta (s : symmetric_positive_definite_imaginary Ω) (a : pair_of_rational_vectors (Fin g)) : ∃ b, 2 • b ∈ growth_condition_transcendence_degree_bounds_6 _ ∧ relation_data_fast_growing_bounds_algebraic Ω (replace_form (a + b)) ≠ 0 := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (s.vector_x_one_ne_zero even_two two_ne_zero ((2 : ℝ)⁻¹ • replace_form a))
  refine ⟨project_to_tail b, smul_lift_in_lattice two_ne_zero b, fun e => hb ?_⟩
  have : ((2 : ℕ) : ℝ) • (2 : ℝ)⁻¹ • replace_form a + scaled_y0 b = replace_form (a + project_to_tail b) := by
    ext i <;> simp [replace_form, scaled_y0, project_to_tail]
  simp only [ring_automorphism_lifting.K.to_int_finsupp, sqrt_eight_lambda_eta, this, e, mul_zero, Pi.zero_apply]

theorem nonvanishing_theta_even_modulus (d : 2 ∣ r) (z : r ≠ 0) (s : symmetric_positive_definite_imaginary Ω) {k t : ℤ} (h : k = 1 + (2 : ℕ) * t) :
    bounded_matrix_structure fun b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r => relation_data_fast_growing_bounds_algebraic Ω (replace_form (prod_map_scalar_id k (project_to_tail b))) ≠ 0 := fun b => by
  obtain ⟨u, u₁, sum_problem_instance_parameters⟩ := exists_shift_nonvanishing_theta s (prod_map_scalar_id k (project_to_tail b))
  obtain ⟨b', e⟩ := exists_representative_mod_lattice z (a := project_to_tail b + u) (by
    obtain ⟨x, rfl⟩ := d
    rw [smul_add]
    refine add_mem (smul_lift_in_lattice z b) ?_
    rw [mul_comm, mul_smul]
    exact nsmul_mem u₁ _)
  refine ⟨b', ?_, fun o => sum_problem_instance_parameters ?_⟩
  · convert sub_mem (nsmul_mem u₁ 2) (nsmul_mem e 4) using 1
    module
  · have := (linear_form_preservation s one_ne_zero).affine_transform (prod_map_scalar_id k (project_to_tail b')) _ (sub_mem (shift_preserves_lattice_analytic_bounds_quadratic_forms k e) (shift_minus_identity_in_lattice h u₁))
    beta_reduce at this
    rw [o, mul_zero] at this
    rw [← this]
    congr 2
    simp only [map_sub, map_add]
    abel

end lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

end
