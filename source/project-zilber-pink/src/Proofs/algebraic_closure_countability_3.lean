import Proofs.determinant_eval_invariance
import Proofs.congruence_subgroup_action
import Proofs.dual_submodule_transfer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transcendence_flatness_framework.P
open Matrix Complex MvPolynomial automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.transfer_structure_congruence.Ab almost_complex_lattice_automorphic.H
open almost_complex_lattice_automorphic.transfer_structure_congruence (taylor_determinant SL determinant_cross_symmetry nonvanishing_jacobian_condition relation_M_transitive relation_M_symmetric congruent_mod_N_refl approx_cong_mul approx_cong_of_dvd)
open almost_complex_lattice_automorphic.transfer_structure_congruence.polynomial_vanishing_transfer (cons_vector_def eval_pair_in eval_map_eq_ev)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C proportional_entries_from)
open scoped IntermediateField

theorem iff_is_algebraic {x : ℂ} : x ∈ algebraic_closure_Q_in_C ↔ vanishing_ideal_cone_geometry x := mem_algebraicClosure_iff
theorem algebraic_closure_is_countable : Countable algebraic_closure_Q_in_C := ((Algebraic.countable ℚ ℂ).mono fun _ => iff_is_algebraic.1).to_subtype
theorem is_algebraic_transitive_algebraic_bounds_and_galois_orbit_estimates {F E : Type} [Field F] [Field E] [Algebra F E] {x : E} (h : IsAlgebraic (algebraicClosure F E) x) :
    IsAlgebraic F x := h.restrictScalars F
theorem element_is_algebraic_over_integers {x : ℂ} (h : IsAlgebraic algebraic_closure_Q_in_C x) : vanishing_ideal_cone_geometry x := is_algebraic_transitive_algebraic_bounds_and_galois_orbit_estimates h
theorem ring_aut_fixes_primitive_root {ζ a : ℂ} (h : a ∈ ℚ⟮ζ⟯) {σ : ℂ ≃+* ℂ} (e : σ ζ = ζ) : σ a = a :=
  (IntermediateField.adjoin_simple_le_iff (K := (σ.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField fun q =>
    map_ratCast σ q)).2 e h
theorem algebraic_fixed_point {S : Set ℂ} (f : S.Finite) (h : ∀ a ∈ S, vanishing_ideal_cone_geometry a) : ∃ ζ, IsIntegral ℤ ζ ∧ ∀ a ∈ S, a ∈ ℚ⟮ζ⟯ := by
  haveI := f.to_subtype
  haveI := IntermediateField.finiteDimensional_adjoin fun z hz => (h z hz).isIntegral
  obtain ⟨t, ht⟩ := Field.exists_primitive_element ℚ (IntermediateField.adjoin ℚ S)
  obtain ⟨N, triangular_action_conditions, hN⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) t).algebraMap (A := ℂ))).exists_integral_multiple
  refine ⟨N • (t : ℂ), hN, fun a m => (?_ : IntermediateField.adjoin ℚ S ≤ _) (IntermediateField.subset_adjoin _ _ m)⟩
  refine (IntermediateField.lift_top ℚ _).ge.trans ?_
  rw [← ht, IntermediateField.lift_adjoin_simple, IntermediateField.adjoin_simple_le_iff]
  have := div_mem (IntermediateField.mem_adjoin_simple_self ℚ (N • (t : ℂ))) (intCast_mem _ N)
  rwa [show N • (t : ℂ) / N = t from by rw [zsmul_eq_mul, mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 triangular_action_conditions)]] at this
theorem bounded_orbit_implies_special_property (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) {z : ℂ} {B : ℝ} (h : ∀ σ : ℂ ≃+* ℂ, (∀ a, vanishing_ideal_cone_geometry a → σ a = a) → ‖σ z‖ ≤ B) : vanishing_ideal_cone_geometry z := by
  by_contra t
  obtain ⟨n, hn⟩ := exists_nat_gt (B + ‖z‖)
  obtain ⟨σ, a, b⟩ := (a2 algebraic_closure_Q_in_C algebraic_closure_is_countable).1 1 ![z] ![n - z] (algebraicIndependent_iff_transcendental.2 fun q => t (element_is_algebraic_over_integers q))
    (algebraicIndependent_iff_transcendental.2 fun q => t (by simpa using (isAlgebraic_nat n).sub (element_is_algebraic_over_integers q)))
  have := h σ fun x m => a x (iff_is_algebraic.2 m)
  have e := norm_sub_norm_le (n : ℂ) z
  rw [show σ z = n - z from b 0] at this
  rw [Complex.norm_natCast] at e
  linarith

theorem lift_mul_invariance (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) {P : Type} (T : Subalgebra ℂ (P → ℂ)) (nz : ∀ f ∈ T, ∀ g ∈ T, f * g = 0 → f = 0 ∨ g = 0)
    (ρ : (ℂ ≃+* ℂ) → P → P → Prop) (surjectivity_alpha : ∀ σ, (∀ a, vanishing_ideal_cone_geometry a → σ a = a) → ∀ x', ∃ x, ρ σ x x') {R R' : P → ℂ} {𝓔 : Set (P → ℂ)}
    (hE : ∀ f ∈ 𝓔, f ∈ T ∧ ∀ σ x x', ρ σ x x' → f x' = σ (f x)) (m : R ∈ Algebra.adjoin ℂ 𝓔) (m' : R' ∈ Algebra.adjoin ℂ 𝓔)
    (e : R * R' ∈ Submonoid.closure 𝓔) (ne : R * R' ≠ 0) : ∃ z : ℂ, z ≠ 0 ∧ ∃ S : Set ℂ, S.Finite ∧ (∀ a ∈ S, vanishing_ideal_cone_geometry a) ∧
      ∀ σ, (∀ a ∈ S, σ a = a) → ∀ x x', ρ σ x x' → z * R x' = σ (z * R x) := by
  classical
  have cl : ∀ f ∈ Submonoid.closure 𝓔, f ∈ T ∧ ∀ σ x x', ρ σ x x' → f x' = σ (f x) := fun f h =>
    Submonoid.closure_induction hE ⟨one_mem _, fun σ _ _ _ => (map_one σ).symm⟩ (fun f g _ _ a b => ⟨mul_mem a.1 b.1,
      fun σ x x' r => by rw [Pi.mul_apply, Pi.mul_apply, a.2 σ x x' r, b.2 σ x x' r, map_mul]⟩) h
  obtain ⟨t, t1, t2⟩ := Submodule.mem_span_finite_of_mem_span ((Algebra.adjoin_eq_span ℂ 𝓔).le m)
  obtain ⟨t', nz_witness, h_t_prop_2⟩ := Submodule.mem_span_finite_of_mem_span ((Algebra.adjoin_eq_span ℂ 𝓔).le m')
  obtain ⟨κ, i, hi, sp, li⟩ := exists_linearIndependent' ℂ (Subtype.val : ↥(t ∪ t') → P → ℂ)
  haveI := Fintype.ofInjective i hi
  have ce : ∀ j, (Subtype.val ∘ i) j ∈ Submonoid.closure 𝓔 := fun j => (Finset.mem_union.1 (i j).2).elim (@t1 _) (@nz_witness _)
  generalize Subtype.val ∘ i = b at sp li ce
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp.ge (Submodule.span_mono
    (fun f h => Set.mem_range.2 ⟨⟨f, Finset.mem_union_left _ h⟩, rfl⟩) t2))
  obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (sp.ge (Submodule.span_mono
    (fun f h => Set.mem_range.2 ⟨⟨f, Finset.mem_union_right _ h⟩, rfl⟩) h_t_prop_2))
  let L := Fintype.linearCombination ℂ b
  have combined_bound_conditions : ∀ a x, L a x = ∑ j, a j * b j x := fun a x => Finset.sum_apply _ _ _
  have l_commutes_sigma : ∀ σ x x', ρ σ x x' → ∀ a, L (σ ∘ a) x' = σ (L a x) := fun σ x x' h a => by
    simp only [combined_bound_conditions, map_sum, map_mul, (cl _ (ce _)).2 σ x x' h, Function.comp]
  have LT : ∀ a, L a ∈ T := fun a => sum_mem fun j _ => T.smul_mem (cl _ (ce j)).1 _
  have h_zero_smul : ∀ a ∈ Metric.sphere (0 : κ → ℂ) 1, L a ≠ 0 := fun a h z => by
    rw [show a = 0 from funext (Fintype.linearIndependent_iff.1 li a z)] at h
    simp at h
  change L r * L s ∈ _ at e
  change L r * L s ≠ 0 at ne
  generalize hE : L r * L s = E at e ne
  obtain ⟨n, hn⟩ := ((isCompact_sphere (0 : κ → ℂ) 1).prod (isCompact_sphere (0 : κ → ℂ) 1)).elim_directed_cover
    (fun n : ℕ => ⋃ x, {p | ‖E x‖ < n * ‖L p.1 x * L p.2 x‖}) (fun n => isOpen_iUnion fun x => isOpen_lt continuous_const (by
      simp only [combined_bound_conditions]; fun_prop)) (fun p h => by
      obtain ⟨x, hx⟩ := Function.ne_iff.1 fun z => (nz _ (LT p.1) _ (LT p.2) z).elim (h_zero_smul _ h.1) (h_zero_smul _ h.2)
      obtain ⟨n, hn⟩ := exists_nat_gt (‖E x‖ / ‖L p.1 x * L p.2 x‖)
      exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨x, (div_lt_iff₀ (norm_pos_iff.2 hx)).1 hn⟩⟩)
    (directed_of_isDirected_le fun n n' h => Set.iUnion_mono fun x p q => 
      lt_of_lt_of_le q (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (norm_nonneg _)))
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ a a', L a * L a' = E → ‖a‖ * ‖a'‖ ≤ n := fun a a' h => by
    have a0 : ‖a‖ ≠ 0 := fun z => ne (by rw [← h, norm_eq_zero.1 z, map_zero, zero_mul])
    have a1 : ‖a'‖ ≠ 0 := fun z => ne (by rw [← h, norm_eq_zero.1 z, map_zero, mul_zero])
    obtain ⟨x, hx⟩ := Set.mem_iUnion.1 (@hn ((‖a‖ : ℂ)⁻¹ • a, (‖a'‖ : ℂ)⁻¹ • a') ⟨by simp [norm_smul, a0], by simp [norm_smul, a1]⟩)
    replace hx : ‖E x‖ < n * ‖L ((‖a‖ : ℂ)⁻¹ • a) x * L ((‖a'‖ : ℂ)⁻¹ • a') x‖ := hx
    rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_mul_smul_comm, show L a x * L a' x = E x from congrFun h x,
      norm_smul, ← mul_inv, norm_inv, norm_mul, norm_real, norm_real, norm_norm, norm_norm, ← mul_assoc] at hx
    have := lt_of_mul_lt_mul_right ((one_mul _).trans_lt hx) (norm_nonneg _)
    exact ((lt_mul_inv_iff₀ (by positivity)).1 this).le.trans' (one_mul _).ge
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (show s ≠ 0 from fun z => ne (by rw [← hE, z, map_zero, mul_zero]))
  refine ⟨s j, hj, _, Set.finite_range (s j • r), Set.forall_mem_range.2 fun l => bounded_orbit_implies_special_property a2 (B := n) fun σ h => ?_,
    fun σ h x x' q => ?_⟩
  · refine le_trans ?_ (extract_witness_from_existential_bounded_field_degree_framework (σ ∘ r) (σ ∘ s) (funext fun x' => ?_))
    · rw [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, mul_comm]
      exact mul_le_mul (norm_le_pi_norm (σ ∘ r) l) (norm_le_pi_norm (σ ∘ s) j) (norm_nonneg _) (norm_nonneg _)
    · obtain ⟨x, q⟩ := surjectivity_alpha σ h x'
      rw [Pi.mul_apply, l_commutes_sigma σ x x' q, l_commutes_sigma σ x x' q, ← map_mul, (cl _ e).2 σ x x' q, ← hE]; rfl
  · have := l_commutes_sigma σ x x' q (s j • r)
    rwa [show σ ∘ (s j • r) = s j • r from funext fun l => h _ ⟨l, rfl⟩, map_smul] at this

theorem exists_beta_commutation {ι : Type} {σ : ℂ ≃+* ℂ} {a b : ι → ℂ} (h : ∀ I J, σ (a I) * b J = σ (a J) * b I) {I : ι} (z : a I ≠ 0) {r : ℂ}
    (e : b I = r * σ (a I)) (J : ι) : b J = r * σ (a J) :=
  mul_left_cancel₀ ((map_ne_zero σ).2 z) (by rw [h, e]; ring)

variable {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (c : chart_data_structure D) {k M : ℕ}
def witt_vector_twist (M : ℕ) (i : Fin (C.r M)) (x : vec_2 D.n ℝ) : ℂ := C.θ M x i
def Sc (M : ℕ) (σ : ℂ ≃+* ℂ) (x x' : vec_2 D.n ℝ) (s r : ℂ) : Prop := s ≠ 0 ∧ r ≠ 0 ∧ (∀ i, witt_vector_twist C M i x' = s * σ (witt_vector_twist C M i x)) ∧
  ∀ I, taylor_determinant c (witt_vector_twist C M ∘ I) x' = r * σ (taylor_determinant c (witt_vector_twist C M ∘ I) x)
theorem divisor_x_is_variable (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) : ∀ f ∈ symplectic_family_condition D, ∀ f' ∈ symplectic_family_condition D, (∀ x ∈ D.X, f x * f' x = 0) → (∀ x ∈ D.X, f x = 0) ∨ ∀ x ∈ D.X, f' x = 0 := by
  have ir := (le_H_plus_one_times_pi D ⊤ _ matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.top_divides_y0).2.2.2.2.2.2.2.1
  rw [show D.shifted_set ⊤ D.y₀ = D.X from Set.ext fun y => and_iff_left (matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.mem_real_span_top.ge trivial)] at ir
  exact fun f a f' b => ir f f' a.1 b.1
theorem conjugate_sandwich_eq_id (p : 0 < M) (d : 3 ∣ M) {σ : ℂ ≃+* ℂ} (e : σ (C.ζ M) = C.ζ M) : ∀ x' ∈ D.X, ∃ x, C.transfer_relation_at_N σ 1 M x x' := fun x' h => by
  obtain ⟨x, u', a, b⟩ := (C.ex M σ.symm p d (σ.symm_apply_eq.2 e.symm)).1 x' h
  obtain ⟨u, a', b'⟩ := C.inv _ _ _ _ a
  have := approx_cong_mul (congruent_mod_N_refl (A := u M)) b
  rw [mul_one] at this
  exact ⟨x, u, a', relation_M_transitive (relation_M_symmetric this) (b' M p)⟩
theorem scaled_matrix (wz : nonvanishing_jacobian_condition) (disjoint_complement_and_subgroup : determinant_cross_symmetry) (p : 0 < M) (d : 3 ∣ M) (w : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M (C.θ M) k) {σ : ℂ ≃+* ℂ} (e : σ (C.ζ M) = C.ζ M)
    {x x' : vec_2 D.n ℝ} (h : C.transfer_relation_at_N σ 1 M x x') : ∃ s r, Sc C c M σ x x' s r := by
  obtain ⟨u, m, g⟩ := h
  obtain ⟨hx, hx', s, s0, hs⟩ := (C.ex M σ p d e).2 x x' u m g
  have J := disjoint_complement_and_subgroup D C c σ x x' u M k _ (witt_vector_twist C M) (witt_vector_twist C M) p d m (fun i => ⟨componentwise_preserves_property w i, componentwise_preserves_property w i⟩) fun y y' ⟨v, a, b⟩ =>
    ((C.ex M σ p d e).2 y y' v a (relation_M_transitive b g)).2.2
  obtain ⟨I, hI⟩ := (wz D M _ _ _ p d (C.base M p d).1 c x hx).2
  obtain ⟨I', hI'⟩ := (wz D M _ _ _ p d (C.base M p d).1 c x' hx').2
  have := exists_beta_commutation J hI (div_mul_cancel₀ _ ((map_ne_zero σ).2 hI)).symm
  exact ⟨s, _, s0, left_ne_zero_of_mul ((this I').symm.trans_ne hI'), congrFun hs, this⟩

theorem integral_element_with_power_relation (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (wo : group_action_analytic_solution.jacobian_determinant_bound_group_action_analytic_solution) (wz : nonvanishing_jacobian_condition) (disjoint_complement_and_subgroup : determinant_cross_symmetry) (p : 0 < M) (d : 3 ∣ M) (w : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M (C.θ M) k) :
    ∃ ζ z : ℂ, IsIntegral ℤ ζ ∧ C.ζ M ∈ ℚ⟮ζ⟯ ∧ z ≠ 0 ∧ ∀ σ x x', σ ζ = ζ → C.transfer_relation_at_N σ 1 M x x' →
      ∃ s r, Sc C c M σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1) := by
  obtain ⟨B, al⟩ := C.base M p d
  have S := @scaled_matrix D C c k M wz disjoint_complement_and_subgroup p d w
  have twist_map := fun I => iterated_product_property c wo (F := witt_vector_twist C M ∘ I) fun _ => componentwise_preserves_property w _
  choose R r1 r2 using fun I => (w.2 _ _).1 (power_preserves_property_diagonalization_polynomial_relations (twist_map I) k)
  replace r2 : ∀ I, ∀ x ∈ D.X, eval (C.θ M x) (R I) = taylor_determinant c (witt_vector_twist C M ∘ I) x ^ k := fun I x h => (r2 I x h).symm
  replace twist_map : ∀ I, taylor_determinant c (witt_vector_twist C M ∘ I) ∈ symplectic_family_condition D := fun I => (twist_map I).1
  replace wz : ∀ x ∈ D.X, ∃ I, taylor_determinant c (witt_vector_twist C M ∘ I) x ≠ 0 := fun x h => (wz D M _ _ _ p d B c x h).2
  have amf_construction : ∀ i, witt_vector_twist C M i ∈ symplectic_family_condition D := B.jet_implies
  generalize (c.N + 1) * k + 1 = j at r1 ⊢
  obtain ⟨i₀, h0⟩ : ∃ i, witt_vector_twist C M i D.y₀ ≠ 0 := Function.ne_iff.1 (B.model.ne _ zero_mem_V)
  obtain ⟨T, hT, h1⟩ := B.model.Z_F_family _ zero_mem_V
  obtain ⟨I₀, h2⟩ := wz _ zero_mem_V
  obtain ⟨m, hm⟩ : X i₀ * ∏ i ∈ T, X i ∈ (Ideal.span ({P : MvPolynomial _ ℂ | ∃ e, P.IsHomogeneous e ∧
      ∀ x ∈ D.X, eval (C.θ M x) P = 0} ∪ Set.range R)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), zeroLocus_span]
    intro v boolean_component_weight
    by_contra q
    simp only [map_mul, map_prod, aeval_X] at q
    obtain ⟨x, hx, s, s0, rfl⟩ := B.model.image v (fun z => q (by rw [z]; simp)) ⟨T, hT, right_ne_zero_of_mul q⟩
      fun e P a b => boolean_component_weight P (.inl ⟨e, a, b⟩)
    obtain ⟨I, hI⟩ := wz x hx
    have : eval (s • C.θ M x) (R I) = 0 := boolean_component_weight _ (.inr ⟨I, rfl⟩)
    rw [solution_constraints.hom_preserves_smul (r1 I), r2 I x hx] at this
    exact mul_ne_zero (pow_ne_zero _ s0) (pow_ne_zero _ hI) this
  let P := {x // x ∈ D.X ∧ witt_vector_twist C M i₀ x ≠ 0 ∧ taylor_determinant c (witt_vector_twist C M ∘ I₀) x ≠ 0}
  let u : Fin (C.r M) → P → ℂ := fun i x => witt_vector_twist C M i x / witt_vector_twist C M i₀ x
  let ρ : _ → P → ℂ := fun I x => taylor_determinant c (witt_vector_twist C M ∘ I) x / taylor_determinant c (witt_vector_twist C M ∘ I₀) x
  let 𝓣 : Subalgebra ℂ (P → ℂ) :=
    { carrier := {φ | ∃ g ∈ symplectic_family_condition D, ∃ h ∈ symplectic_family_condition D, ∀ x : P, g x ≠ 0 ∧ φ x = h x / g x}
      mul_mem' := fun ⟨_, a, _, b, e⟩ ⟨_, a', _, b', e'⟩ => ⟨_, mul_mem a a', _, mul_mem b b', fun x =>
        ⟨mul_ne_zero (e x).1 (e' x).1, by rw [Pi.mul_apply, (e x).2, (e' x).2, div_mul_div_comm]; rfl⟩⟩
      add_mem' := fun ⟨_, a, _, b, e⟩ ⟨_, a', _, b', e'⟩ => ⟨_, mul_mem a a', _, add_mem (mul_mem b a') (mul_mem a b'), fun x =>
        ⟨mul_ne_zero (e x).1 (e' x).1, by rw [Pi.add_apply, (e x).2, (e' x).2, div_add_div _ _ (e x).1 (e' x).1]; rfl⟩⟩
      algebraMap_mem' := fun r => ⟨1, one_mem _, _, (symplectic_family_condition D).algebraMap_mem r, fun x => ⟨one_ne_zero, (div_one _).symm⟩⟩ }
  have kill : ∀ f ∈ symplectic_family_condition D, (∀ x : P, f x = 0) → ∀ x ∈ D.X, f x = 0 := fun f a b =>
    (divisor_x_is_variable le_H_plus_one_times_pi f a _ (mul_mem (amf_construction i₀) (twist_map I₀)) fun x hx => mul_eq_zero.2 (or_iff_not_imp_right.2 fun q =>
      b ⟨x, hx, mul_ne_zero_iff.1 q⟩)).resolve_right fun q => mul_ne_zero h0 h2 (q _ zero_mem_V)
  have neg_units_bounded : ∀ (x : P) e (Q : MvPolynomial _ ℂ), Q.IsHomogeneous e →
      eval (fun i => u i x) Q = eval (C.θ M x) Q / witt_vector_twist C M i₀ x ^ e := fun x e Q h => by
    rw [show (fun i => u i x) = (witt_vector_twist C M i₀ x)⁻¹ • C.θ M x from funext fun _ => div_eq_inv_mul _ _, solution_constraints.hom_preserves_smul h, inv_pow,
      div_eq_inv_mul]
  have unit_valuation_one_implies_isometry := fun (x : P) I => (neg_units_bounded x j _ (r1 I)).trans (congrArg (· / _) (r2 I x x.2.1))
  have ev : ∀ Q, (fun x : P => eval (fun i => u i x) Q) ∈ Algebra.adjoin ℂ (Set.range u ∪ Set.range ρ) :=
    eval_pair_in fun i => Algebra.subset_adjoin (.inl ⟨i, rfl⟩)
  have dvd_map : (fun x : P => eval (fun i => u i x) ((X i₀ * ∏ i ∈ T, X i) ^ m) / eval (fun i => u i x) (R I₀)) ∈
      Algebra.adjoin ℂ (Set.range u ∪ Set.range ρ) := by
    generalize (X i₀ * ∏ i ∈ T, X i : MvPolynomial _ ℂ) ^ m = Q at hm
    induction hm using Submodule.span_induction with
    | mem Q h =>
      rcases h with ⟨e, a, b⟩ | ⟨I, rfl⟩
      · simp only [neg_units_bounded _ e Q a, fun x : P => b x x.2.1, zero_div]; exact zero_mem _
      · simp only [unit_valuation_one_implies_isometry, fun x : P => div_div_div_cancel_right₀ (pow_ne_zero j x.2.2.1), ← div_pow]
        exact _root_.pow_mem (Algebra.subset_adjoin (.inr ⟨I, rfl⟩)) k
    | zero => simp only [map_zero, zero_div]; exact zero_mem _
    | add Q Q' _ _ a b => simp only [map_add, add_div]; exact add_mem a b
    | smul a Q _ b => simp only [smul_eq_mul, map_mul, mul_div_assoc]; exact mul_mem (ev a) b
  have pr : ((fun x : P => eval (fun i => u i x) (R I₀)) * fun x : P => eval (fun i => u i x) ((X i₀ * ∏ i ∈ T, X i) ^ m) /
      eval (fun i => u i x) (R I₀)) = (u i₀ * ∏ i ∈ T, u i) ^ m := funext fun x => by
    rw [Pi.mul_apply, mul_div_cancel₀ _ ((unit_valuation_one_implies_isometry x I₀).trans_ne (div_ne_zero (pow_ne_zero _ x.2.2.2) (pow_ne_zero _ x.2.2.1)))]
    simp only [map_pow, map_mul, map_prod, eval_X, Pi.pow_apply, Pi.mul_apply, Finset.prod_apply]
  have make_tuple : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ M) = C.ζ M → ∀ x' : P, ∃ x : P, σ (C.ζ M) = C.ζ M ∧ C.transfer_relation_at_N σ 1 M x x' := fun σ e x' => by
    obtain ⟨x, h⟩ := conjugate_sandwich_eq_id C p d e _ x'.2.1
    obtain ⟨s, r, -, -, a, b⟩ := S e h
    exact ⟨⟨x, (C.wf _ _ _ _ h.choose_spec.1).1, (map_ne_zero σ).1 (right_ne_zero_of_mul ((a _).symm.trans_ne x'.2.2.1)),
      (map_ne_zero σ).1 (right_ne_zero_of_mul ((b _).symm.trans_ne x'.2.2.2))⟩, e, h⟩
  obtain ⟨z, z0, Z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := lift_mul_invariance a2 𝓣 (fun f ⟨g, _, h, b, e⟩ f' ⟨g', _, h', b', e'⟩ q => (divisor_x_is_variable le_H_plus_one_times_pi h b h' b'
      (kill _ (mul_mem b b') fun x => by
        have := congrFun q x
        rw [Pi.mul_apply, (e x).2, (e' x).2, div_mul_div_comm] at this
        exact (div_eq_zero_iff.1 this).resolve_right (mul_ne_zero (e x).1 (e' x).1))).imp
      (fun q => funext fun x => by rw [(e x).2, q _ x.2.1, zero_div]; rfl) fun q => funext fun x => by
        rw [(e' x).2, q _ x.2.1, zero_div]; rfl) _ (fun σ h => make_tuple σ (h _ al)) (by
      rintro _ (⟨i, rfl⟩ | ⟨I, rfl⟩)
      · refine ⟨⟨_, amf_construction i₀, _, amf_construction i, fun x => ⟨x.2.2.1, rfl⟩⟩, fun σ x x' h => ?_⟩
        obtain ⟨s, r, s0, -, a, -⟩ := S h.1 h.2
        simp only [u, a, map_div₀, mul_div_mul_left _ _ s0]
      · refine ⟨⟨_, twist_map I₀, _, twist_map I, fun x => ⟨x.2.2.2, rfl⟩⟩, fun σ x x' h => ?_⟩
        obtain ⟨s, r, -, height_zero_real, -, a⟩ := S h.1 h.2
        simp only [ρ, a, map_div₀, mul_div_mul_left _ _ height_zero_real]) (ev (R I₀)) dvd_map
    (pr ▸ _root_.pow_mem (mul_mem (Submonoid.subset_closure (.inl ⟨_, rfl⟩)) (prod_mem fun i _ =>
      Submonoid.subset_closure (.inl ⟨_, rfl⟩))) m) (pr ▸ Function.ne_iff.2 ⟨⟨_, zero_mem_V, h0, h2⟩, pow_ne_zero m
        (mul_ne_zero (div_ne_zero h0 h0) ((Finset.prod_apply _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i hi =>
          div_ne_zero (Finset.prod_ne_zero_iff.1 h1 i hi) h0)))⟩)
  obtain ⟨ζ, i_two_ge_one, inv_gamma_mul_eq_one⟩ := algebraic_fixed_point (integer_matrix_one.insert (C.ζ M)) (Set.forall_mem_insert.2 ⟨al, total_scale⟩)
  refine ⟨ζ, z, i_two_ge_one, inv_gamma_mul_eq_one _ (.inl rfl), z0, fun σ x x' e h => ?_⟩
  have e' := ring_aut_fixes_primitive_root (inv_gamma_mul_eq_one _ (.inl rfl)) e
  have key : ∀ y y' s r, C.transfer_relation_at_N σ 1 M y y' → Sc C c M σ y y' s r → ∀ I, z * eval (C.θ M y') (R I) - σ z * eval (C.θ M y')
      (map (σ : ℂ →+* ℂ) (R I)) = (z * r ^ k - σ z * s ^ j) * σ (taylor_determinant c (witt_vector_twist C M ∘ I) y) ^ k := fun y y' s r ⟨_, h, _⟩ a I => by
    rw [r2 I _ (C.wf _ _ _ _ h).2.1, a.2.2.2, show C.θ M y' = s • fun i => σ (C.θ M y i) from funext a.2.2.1,
      solution_constraints.hom_preserves_smul ((r1 I).map _), ← eval_map_eq_ev, r2 I _ (C.wf _ _ _ _ h).1, map_pow]
    ring
  obtain ⟨s, r, a⟩ := S e' h
  obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ h.choose_spec.1
  obtain ⟨I, hI⟩ := wz x hx
  refine ⟨s, r, a, sub_eq_zero.1 ((mul_eq_zero.1 ((key x x' s r h a I).symm.trans (kill _ (sub_mem ((symplectic_family_condition D).smul_mem
    (eval_pair_in amf_construction (R I)) z) ((symplectic_family_condition D).smul_mem (eval_pair_in amf_construction (map (σ : ℂ →+* ℂ) (R I))) (σ z))) (fun y' => ?_) x' hx'))).resolve_right
      (pow_ne_zero _ ((map_ne_zero σ).2 hI)))⟩
  obtain ⟨y, h⟩ := make_tuple σ e' y'
  obtain ⟨s, r, a⟩ := S e' h.2
  have := power_p_minus_one_in_closure σ (fun a m => ring_aut_fixes_primitive_root (inv_gamma_mul_eq_one a (.inr m)) e) y y' h
  have n1 := (map_ne_zero σ).2 y.2.2.1
  have shift_two := (map_ne_zero σ).2 y.2.2.2
  have degree_triple := a.1
  simp only [unit_valuation_one_implies_isometry, a.2.2.1, a.2.2.2, map_mul, map_div₀, map_pow, mul_pow] at this
  refine (key y y' s r h.2 a I).trans (mul_eq_zero_of_left (sub_eq_zero.2 ?_) _)
  field_simp at this
  linear_combination this

theorem insert_root {n k : ℕ} {s s' r r' A B t z z' : ℂ} (s0 : s ≠ 0) (s1 : s' ≠ 0) (a0 : A ≠ 0) (index_three : B ≠ 0) (z0 : z' ≠ 0)
    (a : z * r ^ k = z' * s ^ (n * k + 1)) (b : z * r' ^ k = z' * s' ^ (n * k + 1)) (e : t = s' * A ^ k / B ^ k)
    (h : s ^ n * (r' / B ^ (n * k + 1)) = t ^ n * r / A ^ (n * k + 1)) : t = s := by
  have h1 : s ^ n * r' * A = s' ^ n * r * B := by
    rw [e, div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k, pow_succ, pow_succ] at h
    field_simp at h
    linear_combination h
  have h2 := congrArg (z * · ^ k) h1
  simp only [mul_pow, ← pow_mul] at h2
  rw [e, div_eq_iff (pow_ne_zero _ index_three)]
  refine mul_left_cancel₀ (mul_ne_zero z0 (mul_ne_zero (pow_ne_zero (n * k) s0) (pow_ne_zero (n * k) s1))) ?_
  linear_combination h2 - s ^ (n * k) * A ^ k * b + s' ^ (n * k) * B ^ k * a

omit C c in
theorem eqv_scaling (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (cn : image_density_property) (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (wo : group_action_analytic_solution.jacobian_determinant_bound_group_action_analytic_solution) (wz : nonvanishing_jacobian_condition) (disjoint_complement_and_subgroup : determinant_cross_symmetry)
    (sl : SL) : scaling_existence_property := fun D C c k w => by
  obtain ⟨ζ, z, i_two_ge_one, inv_gamma_mul_eq_one, z0, H⟩ := integral_element_with_power_relation C c a2 le_H_plus_one_times_pi wo wz disjoint_complement_and_subgroup three_pos dvd_rfl w
  refine ⟨ζ, z, ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩, z0, fun σ u α β M e a b p U => ?_⟩
  have B := (C.base 3 three_pos dvd_rfl).1
  replace H := fun x x' v (m : C.is_Galois_equivariant_pair σ x x' v) => H σ x x' e ⟨v, m, (C.wf _ _ _ _ m).2.2.1⟩
  replace wz : ∀ x ∈ D.X, ∃ I, taylor_determinant c (coefficient_true_branch C ∘ I) x ≠ 0 := fun x h => (wz D 3 _ _ _ three_pos dvd_rfl B c x h).2
  obtain ⟨M₁, p₁, d₁, f₁, -⟩ := existence_of_divisibility_bound c lv wo sl w a
  obtain ⟨M₂, p₂, -, f₂, -⟩ := existence_of_divisibility_bound c lv wo sl w b
  have p₃ : 0 < M₁ * M₂ * M := by positivity
  have d₃ : 3 ∣ M₁ * M₂ * M := (d₁.mul_right _).mul_right _
  have f₀ : ∀ i, D.symplectic_change_of_basis (M₁ * M₂ * M) k (coefficient_true_branch C i) := fun i => divisibility_preserves_modular_property lv d₃ (componentwise_preserves_property w i)
  replace f₁ := fun i => divisibility_preserves_modular_property lv ((dvd_mul_right M₁ M₂).mul_right M) (f₁ i)
  replace f₂ := fun i => divisibility_preserves_modular_property lv ((dvd_mul_left M₂ M₁).mul_right M) (f₂ i)
  have J : ∀ x x', C.transfer_relation_at_N σ u M x x' → ∀ w (ι : Type) (F F' : ι → vec_2 D.n ℝ → ℂ), 
      (∀ i, D.symplectic_change_of_basis (M₁ * M₂ * M) w (F i) ∧ D.symplectic_change_of_basis (M₁ * M₂ * M) w (F' i)) →
      (∀ x x', C.transfer_relation_at_N σ u M x x' → ∃ s : ℂ, s ≠ 0 ∧ ∀ i, F' i x' = s * σ (F i x)) → ∀ I J : Fin (c.N + 1) → ι,
        σ (taylor_determinant c (F ∘ I) x) * taylor_determinant c (F' ∘ J) x' = σ (taylor_determinant c (F ∘ J) x) * taylor_determinant c (F' ∘ I) x' := fun x x' ⟨v, m, g⟩ w ι F F' f q =>
    disjoint_complement_and_subgroup D C c σ x x' v _ w ι F F' p₃ d₃ m f fun y y' r =>
      let ⟨v', m', g'⟩ := ((transfer_structure_congruence.zero_ring_subsingleton D (transfer_structure_congruence.transfer_from_class C) σ x x' v m).2.2.2 _ y y' p₃ d₃ r).1 M (dvd_mul_left _ _)
      let ⟨s, s0, h⟩ := q y y' ⟨v', m', relation_M_transitive g' g⟩
      ⟨s, s0, funext h⟩
  have n := fun x (h : x ∈ D.X) => (map_ne_zero σ).2 (eval_nonvanishing cn a h)
  have T : ∀ x ∈ D.X, ∀ x' s r, Sc C c 3 σ (map_submodule_by_linear D α x) (map_submodule_by_linear D β x') s r → ∀ i, e_is_idempotent β k (coefficient_true_branch C i) x' =
      s * σ (D.twisted_determinant (le_pow_base_bound α) x) ^ k / D.twisted_determinant (le_pow_base_bound β) x' ^ k * σ (e_is_idempotent α k (coefficient_true_branch C i) x) := fun x h x' s r q i => by
    have := n x h
    rw [e_is_idempotent, e_is_idempotent, show coefficient_true_branch C i (map_submodule_by_linear D β x') = s * σ (coefficient_true_branch C i (map_submodule_by_linear D α x)) from q.2.2.1 i, map_div₀, map_pow]
    field_simp
  have height_bound_implications : ∀ x x', C.transfer_relation_at_N σ u M x x' → ∃ s r, (Sc C c 3 σ x x' s r ∧ z * r ^ k = σ z * s ^ ((c.N + 1) * k + 1)) ∧
      ∀ i, e_is_idempotent β k (coefficient_true_branch C i) x' = s * σ (e_is_idempotent α k (coefficient_true_branch C i) x) := fun x x' m => by
    obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ m.choose_spec.1
    obtain ⟨s, r, q, q'⟩ := H _ _ _ m.choose_spec.1
    obtain ⟨s₁, r₁, q₁, q₁'⟩ := H _ _ _ (U x x' m).choose_spec
    obtain ⟨i, hi⟩ : ∃ i, coefficient_true_branch C i x ≠ 0 := Function.ne_iff.1 (B.model.ne x hx)
    obtain ⟨j, hj⟩ : ∃ i, coefficient_true_branch C i (map_submodule_by_linear D α x) ≠ 0 := Function.ne_iff.1 (B.model.ne _ (eval_preserves_domain a hx))
    obtain ⟨I, hI⟩ := wz _ (eval_preserves_domain a hx)
    obtain ⟨I', hI'⟩ := wz x hx
    have E := J x x' m (k + k) _ (fun (p : _ × _) x => coefficient_true_branch C p.1 x * e_is_idempotent α k (coefficient_true_branch C p.2) x)
      (fun p x => coefficient_true_branch C p.1 x * e_is_idempotent β k (coefficient_true_branch C p.2) x) (fun p => ⟨bounded_fn_mul (f₀ _) (f₁ _), bounded_fn_mul (f₀ _) (f₂ _)⟩) (fun y y' m => by
        obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ m.choose_spec.1
        obtain ⟨s, r, q, -⟩ := H _ _ _ m.choose_spec.1
        obtain ⟨s₁, r₁, q₁, -⟩ := H _ _ _ (U y y' m).choose_spec
        exact ⟨_, mul_ne_zero q.1 (div_ne_zero (mul_ne_zero q₁.1 (pow_ne_zero k (n y hy))) (pow_ne_zero k (eval_nonvanishing cn b hy'))),
          fun p => by rw [T y hy y' _ _ q₁, show coefficient_true_branch C p.1 y' = s * σ (coefficient_true_branch C p.1 y) from q.2.2.1 _, map_mul, mul_mul_mul_comm]⟩)
      (fun l => (I' l, j)) fun l => (i, I l)
    have w_of_EE_identity : ∀ γ, (∀ i, D.smooth_decay_condition (e_is_idempotent γ k (coefficient_true_branch C i))) → D.matroid_isomorphism D γ → ∀ y ∈ D.X,
        taylor_determinant c ((fun (p : _ × _) x => coefficient_true_branch C p.1 x * e_is_idempotent γ k (coefficient_true_branch C p.2) x) ∘ fun l => (I' l, j)) y =
          e_is_idempotent γ k (coefficient_true_branch C j) y ^ (c.N + 1) * taylor_determinant c (witt_vector_twist C 3 ∘ I') y ∧
        taylor_determinant c ((fun (p : _ × _) x => coefficient_true_branch C p.1 x * e_is_idempotent γ k (coefficient_true_branch C p.2) x) ∘ fun l => (i, I l)) y = witt_vector_twist C 3 i y ^ (c.N + 1) *
          (taylor_determinant c (witt_vector_twist C 3 ∘ I) (map_submodule_by_linear D γ y) / D.twisted_determinant (le_pow_base_bound γ) y ^ ((c.N + 1) * k + 1)) := fun γ o g y h =>
      ⟨(sum_family_eventually_eq c (fun _ _ _ => mul_comm _ _) h).trans (scalar_factor_pulls_from_vandermonde c hc ce cn (F := coefficient_true_branch C ∘ I') h (o j) fun _ => (f₀ _).1.1),
        (scalar_factor_pulls_from_vandermonde c hc ce cn (F := fun l => e_is_idempotent γ k (coefficient_true_branch C (I l))) h (f₀ i).1.1 fun _ => o _).trans
          (congrArg _ (composition_evaluation_identity c hc ce cn (F := coefficient_true_branch C ∘ I) g h fun _ => (f₀ _).1.1))⟩
    obtain ⟨e1, e2⟩ := w_of_EE_identity α (fun i => (f₁ i).1.1) a x hx
    obtain ⟨g_inverse_lipschitz, eventually_property_c_at_top⟩ := w_of_EE_identity β (fun i => (f₂ i).1.1) b x' hx'
    rw [e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, T x hx x' _ _ q₁, q.2.2.1, q.2.2.2, q₁.2.2.2] at E
    refine ⟨s, r, ⟨q, q'⟩, fun l => (T x hx x' _ _ q₁ l).trans (congrArg (· * _) (insert_root q.1 q₁.1 (n x hx) (eval_nonvanishing cn b hx')
      ((map_ne_zero σ).2 z0) q' q₁' rfl (mul_left_cancel₀ ((map_ne_zero σ).2 (mul_ne_zero (mul_ne_zero hI hI') (pow_ne_zero
        (c.N + 1) (mul_ne_zero hi (div_ne_zero hj (pow_ne_zero k (eval_nonvanishing cn a hx))))))) ?_)))⟩
    generalize s₁ * σ (D.twisted_determinant (le_pow_base_bound α) x) ^ k / D.twisted_determinant (le_pow_base_bound β) x' ^ k = t at E ⊢
    change σ (taylor_determinant c (witt_vector_twist C 3 ∘ I) (map_submodule_by_linear D α x) * taylor_determinant c (witt_vector_twist C 3 ∘ I') x * (witt_vector_twist C 3 i x * e_is_idempotent α k (coefficient_true_branch C j) x) ^ (c.N + 1)) * _ =
      σ (taylor_determinant c (witt_vector_twist C 3 ∘ I) (map_submodule_by_linear D α x) * taylor_determinant c (witt_vector_twist C 3 ∘ I') x * (witt_vector_twist C 3 i x * e_is_idempotent α k (coefficient_true_branch C j) x) ^ (c.N + 1)) * _
    simp only [map_mul, map_pow, map_div₀, mul_pow] at E ⊢
    linear_combination E
  intro x x' m
  obtain ⟨s, r, ⟨q, q'⟩, t⟩ := height_bound_implications x x' m
  obtain ⟨I, hI⟩ := wz x (C.wf _ _ _ _ m.choose_spec.1).1
  have E := exists_beta_commutation (J x x' m k _ (Sum.elim (coefficient_true_branch C) fun i => e_is_idempotent α k (coefficient_true_branch C i)) (Sum.elim (coefficient_true_branch C) fun i => e_is_idempotent β k (coefficient_true_branch C i))
    (Sum.rec (fun i => ⟨f₀ i, f₀ i⟩) fun i => ⟨f₁ i, f₂ i⟩) fun y y' m =>
      let ⟨s, _, q, t⟩ := height_bound_implications y y' m; ⟨s, q.1.1, Sum.rec q.1.2.2.1 t⟩) (I := .inl ∘ I) hI (q.2.2.2 I)
  refine ⟨s, q.1, fun i => ⟨q.2.2.1 i, t i⟩, fun a => ?_⟩
  have e1 := E (Function.update (.inl ∘ a.1) a.2.1 (.inr a.2.2))
  simp only [Function.comp_update] at e1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w.1.ne'
  rw [sign_form, sign_form, show taylor_determinant c (coefficient_true_branch C ∘ a.1) x' = r * σ (taylor_determinant c (coefficient_true_branch C ∘ a.1) x) from q.2.2.2 _, show taylor_determinant c (Function.update (coefficient_true_branch C ∘ a.1) a.2.1
    (e_is_idempotent β (k + 1) (coefficient_true_branch C a.2.2))) x' = r * σ (taylor_determinant c (Function.update (coefficient_true_branch C ∘ a.1) a.2.1 (e_is_idempotent α (k + 1) (coefficient_true_branch C a.2.2))) x) from e1,
    map_mul, map_mul, map_pow, ← mul_assoc (s ^ _), mul_comm (s ^ _), ← q', Nat.add_sub_cancel]
  ring

omit C c in
theorem p_adic_norm_formula (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (wz : nonvanishing_jacobian_condition) (pc : transfer_structure_congruence.expressible_by_small_circuit) (hk : transfer_structure_congruence.tensor_extension_with_matrix_compatibility) (g : scaling_existence_property) : m_def_14 :=
    fun D C k derive_transcendence_axioms_from_chain => by
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨k₀, w⟩ : ∃ k, good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 (C.θ 3) k := B.full
  obtain ⟨ζ, z, i_two_ge_one, -, H⟩ := g D C c k₀ w
  have ceil_t_pow : ∀ γ x, D.twisted_determinant γ x ^ k = D.twisted_determinant γ x ^ k₀ := by
    rcases eq_or_ne k k₀ with rfl | ne
    · exact fun _ _ => rfl
    obtain ⟨d, hd⟩ : ∃ d, ∀ γ ∈ D.tag_of 3, ∀ x ∈ D.X, D.twisted_determinant (integer_cast_bound_at_level D γ) x ^ (d + 1) = 1 := by
      have e : ∀ γ ∈ D.tag_of 3, ∀ x ∈ D.X, D.twisted_determinant (integer_cast_bound_at_level D γ) x ^ k = D.twisted_determinant (integer_cast_bound_at_level D γ) x ^ k₀ := fun γ a x b =>
        let ⟨i, hi⟩ := Function.ne_iff.1 (B.model.ne x b)
        mul_right_cancel₀ hi (((derive_transcendence_axioms_from_chain i).2 γ a x b).symm.trans ((componentwise_preserves_property w i).2 γ a x b))
      rcases ne.lt_or_gt with h | h <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h <;> refine ⟨d, fun γ a x b => ?_⟩ <;>
        have := e γ a x b <;> rw [add_assoc, pow_add] at this
      · exact (mul_eq_left₀ (pow_ne_zero _ (vector_x cn (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition a) b).1)).1 this.symm
      · exact (mul_eq_left₀ (pow_ne_zero _ (vector_x cn (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition a) b).1)).1 this
    obtain ⟨i₀, h0⟩ : ∃ i, coefficient_true_branch C i D.y₀ ≠ 0 := Function.ne_iff.1 (B.model.ne _ zero_mem_V)
    obtain ⟨I, hI⟩ : ∃ I, taylor_determinant c (coefficient_true_branch C ∘ I) D.y₀ ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl B c _ zero_mem_V).2
    have cs : ∀ i, ∃ a, ∀ x ∈ D.X, coefficient_true_branch C i₀ x ^ d * coefficient_true_branch C i x = a := fun i => by
      have f := bounded_fn_mul (power_preserves_property_diagonalization_polynomial_relations (componentwise_preserves_property w i₀) d) (componentwise_preserves_property w i)
      obtain ⟨P, a, b⟩ := (w.2 0 _).1 ⟨f.1, fun γ a x b => (f.2 γ a x b).trans (by
        rw [← add_one_mul, pow_mul, ← integer_cast_bound_at_level, hd γ a x b, one_pow, mul_zero, pow_zero])⟩
      refine ⟨eval 0 P, fun x h => (b x h).trans ?_⟩
      rw [← zero_smul ℂ (C.θ 3 x), solution_constraints.hom_preserves_smul a, pow_zero, one_mul]
    choose a ha using cs
    haveI : IsEmpty (Fin c.N) := ⟨fun p => mul_ne_zero (pow_ne_zero _ (pow_ne_zero d h0)) hI ((scalar_factor_pulls_from_vandermonde c hc ce cn (F := coefficient_true_branch C ∘ I) zero_mem_V
      (power_preserves_property_diagonalization_polynomial_relations (componentwise_preserves_property w i₀) d).1.1 fun _ => (componentwise_preserves_property w _).1.1).symm.trans ((sum_family_eventually_eq c (F' := fun l _ => a (I l)) (fun l => ha _)
        zero_mem_V).trans (det_eq_zero_of_column_eq_zero p.succ fun l => by simp)))⟩
    obtain ⟨G, -, e⟩ := apply_group_element_at_index c hc ce zero_mem_V
    have e1 : D.pm D.y₀ = 0 := e.symm.trans (Matrix.ext fun i j => by simp [mul_apply])
    have e2 : (D.filter_add_step D.y₀)ᵀ * transpose_relation D.L ℂ * 1 = 0 := matrix_bilinear_form_injective fun u v => by
      rw [← group_action_analytic_solution.bordered_matrix_and_killing_form.bilinear_form_matrix_repr, ← group_action_analytic_solution.bordered_matrix_and_killing_form.bilinear_form_pm_conjugate, e1]; simp
    rw [mul_one, ((isUnit_iff_isUnit_det _).2 (metric_det_is_unit (D := D))).mul_left_eq_zero, transpose_eq_zero] at e2
    simp [data_bundle_almost_complex_lattice_automorphic.twisted_determinant, e2]
  refine ⟨ζ, i_two_ge_one.1.isAlgebraic.extendScalars Int.cast_injective, fun σ x x' x'' u v α β e a b m m' l i j => ?_⟩
  obtain ⟨β', -, l', -, U⟩ := hk D D (transfer_structure_congruence.transfer_from_class C) (transfer_structure_congruence.transfer_from_class C) σ α x x' x'' u v (pc D D C C) a m m'
  obtain ⟨u', m₁, inv_apply_2⟩ := C.inv _ _ _ _ m
  have c1 : transfer_structure_congruence.approx_sequence u := (C.wf _ _ _ _ m).2.2.2.1
  have c2 : transfer_structure_congruence.approx_sequence v := (C.wf _ _ _ _ m').2.2.2.1
  have := transfer_structure_congruence.adjoint_map_commutes (v := fun _ => 1) fun N p => transfer_structure_congruence.commutativity_of_invertible_product (inv_apply_2 N p)
  rw [transfer_structure_congruence.approx_to_adic_matrix_mul, transfer_structure_congruence.one_in_subgroup] at this
  obtain rfl : β = β' := transfer_structure_congruence.matrix_cast_injective (by
    rw [← mul_one (transfer_structure_congruence.mod_p_map β), ← this, ← mul_assoc, ← (transfer_structure_congruence.equiv_iff_rational_matrix_eq c1 c2).1 l, (transfer_structure_congruence.equiv_iff_rational_matrix_eq c1 c2).1 l', mul_assoc, this, mul_one])
  obtain ⟨M, p, U⟩ := U 3 three_pos
  obtain ⟨s, s0, t, -⟩ := H σ u α β M e a b p (fun y y' r => (U y y' r).imp fun _ => And.left) x x' ⟨u, m, congruent_mod_N_refl⟩
  rw [ceil_t_pow, ceil_t_pow, ← div_div, ← div_div, map_div₀]
  exact ((congrArg₂ (· / ·) (t i).2 (t j).1).trans (mul_div_mul_left _ _ s0)).symm

end almost_complex_lattice_automorphic.transcendence_flatness_framework.P
