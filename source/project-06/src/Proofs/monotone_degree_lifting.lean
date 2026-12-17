import Proofs.height_bound_statements
import Proofs.jacobian_solution_uniqueness
import Proofs.jacobian_determinant_transfer
import Proofs.monotone_descent
import Proofs.iterate_growth_monotone
import Proofs.implicit_function_correction
import Proofs.valuation_aeval_commutation
import Proofs.adjoin_finite_generation

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
open NumberField Height MvPolynomial Module bounded_height_framework.V
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework.V.algebraic_independence_bounding (good_function_structure_probabilistic_independence_bounds Lift main_estimates_and_descent has_small_degree_annihilator bounded_dependence_with_constant zero_preserving_map trivial_square_zero_spec cauchy_determinant galois_descent_data_galois_descent_heights unique_witness_height_bound alg_indep_data_algebraic_independence_bounding)
open bounded_height_framework.V.algebraic_independence_bounding.Field (field_extension_data bounded_family_operations)
open bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.field_lifting_and_implicit_function (solution_uniqueness_field_lifting_and_implicit_function_3 jacobian_nondegeneracy_transfer_theorem algebraic_independence_descent_holds approximation_or_embedding_existence_alias implicit_function_solution_existence_instance field_solution_compatibility_under_embedding
  char_zero_lifting_with_derivations_main)
open Fintype (card)

private theorem monotone_degree_field_lifting_and_implicit_function_2 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) (hg : g ≤ g') :
    main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem monotone_degree_field_lifting_and_implicit_function_3 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : bounded_dependence_with_constant g y x)
    (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, monotone_degree_field_lifting_and_implicit_function_2 hb hg, hx⟩

private theorem comm_ring_property_monotone_degree {τ F : Type} [CommRing F] {e e' : ℕ} {t : τ → F} (h : has_small_degree_annihilator e t)
    (he : e ≤ e') : has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, monotone_degree_field_lifting_and_implicit_function_2 hb he, hz⟩

private theorem field_property_monotone_degree {τ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : τ → F}
    (h : height_bound_exists_diophantine_approximation_framework_2 e r t) (he : e ≤ e') : height_bound_exists_diophantine_approximation_framework_2 e' r t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, hc, hz⟩

private theorem monotone_degree_field_lifting_and_implicit_function_4 {g g' : ℕ} {X : transcendence_data_diophantine_approximation_framework_2} {τ γ μ : Type} [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K}
    {c : γ → X.K} {w : μ → X.K} (h : field_extension_data g X y c w) (hg : g ≤ g') : field_extension_data g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => monotone_degree_field_lifting_and_implicit_function_3 (h.size.1 j) hg,
    fun l => monotone_degree_field_lifting_and_implicit_function_3 (h.size.2.1 l) hg, fun i => monotone_degree_field_lifting_and_implicit_function_3 (h.size.2.2 i) hg⟩

private theorem growth_lower_bound_field_lifting_and_implicit_function {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b * b + 2 * b ≤ G b := by
  calc b * b + 2 * b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem iterate_growth_lower_bound_field_lifting_and_implicit_function {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((by omega : G^[k] b ≤ G^[k] b * G^[k] b + 2 * G^[k] b).trans (growth_lower_bound_field_lifting_and_implicit_function hG _))

private theorem iterate_monotone_in_exponent_height_bounds_transfer {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (iterate_growth_lower_bound_field_lifting_and_implicit_function hG k b'))

private theorem lift_iterate_bound_parametrized_height_bounds_3_2 {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (iterate_monotone_in_exponent_height_bounds_transfer hL.1 hi le_rfl).trans (hL.2 b)

private theorem lift_growth_at_least_2b {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (k b : ℕ) : 2 * G^[k] b ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (by omega : 2 * G^[k] b ≤ G^[k] b * G^[k] b + 2 * G^[k] b).trans (growth_lower_bound_field_lifting_and_implicit_function hG _)

private theorem card_sum_bound_by_iterate {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g : ℕ} {σ ν : Type} [Fintype σ] [DecidableEq σ]
    [Fintype ν] (B : Type) [Fintype B] (hB : card B ≤ card (σ → σ ⊕ ν)) (hg : card (σ ⊕ ν) ≤ g) :
    card σ + card B ≤ G g := by
  have hs : card σ ≤ g := by rw [Fintype.card_sum] at hg; omega
  have hP : card B ≤ (g + 2) ^ g := by
    refine hB.trans ?_
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hs)
  have h1 : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  calc card σ + card B ≤ g + (g + 2) ^ g := by omega
    _ ≤ (g + 2) ^ g * (g + 2) ^ 2 := by
      have h2 : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
      rw [h2]
      nlinarith [Nat.mul_le_mul_right g h1]
    _ = (g + 2) ^ (g + 2) := (pow_add _ _ _).symm
    _ ≤ G g := hG.2 g

private theorem field_val_agrees_with_phi {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {a : K} (h : a ∈ z.A) :
    z.val a = z.φ ⟨a, h⟩ := by
  simp [pointed_stalk_hom.val, h]

private theorem nonzero_determinant_implies_nonzero_entry_field_lifting_and_implicit_function {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Field F] {x : ι → F}
    {v : σ → ι → F} {I : σ → ι} (h : cauchy_determinant x v I ≠ 0) (t : σ) : x (I t) ≠ 0 := by
  intro h0
  exact h (Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [h0])

private theorem determinant_preservation_under_embedding {σ ι K F : Type} [Fintype σ] [DecidableEq σ] [Field K] [Field F] (z : pointed_stalk_hom K F)
    {x' : ι → K} {v' : σ → ι → K} {x : ι → F} {v : σ → ι → F} {I : σ → ι}
    (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (boolean_component_weight : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l)
    (hinv : ∀ t, (x' (I t))⁻¹ ∈ z.A) (kernel_nonzero : cauchy_determinant x v I ≠ 0) :
    cauchy_determinant x' v' I ≠ 0 ∧ z.val (cauchy_determinant x' v' I) = cauchy_determinant x v I := by
  let M : Matrix σ σ z.A := Matrix.of fun s t => ⟨v' s (I t) * (x' (I t))⁻¹, z.A.mul_mem (boolean_component_weight s (I t)).1 (hinv t)⟩
  have det_bound_divisibility : cauchy_determinant x' v' I = (M.det : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    unfold cauchy_determinant
    congr 1
    ext s t
    simp [M, div_eq_mul_inv]
  have h_log_height_6 : ∀ t, z.φ ⟨(x' (I t))⁻¹, hinv t⟩ = (x (I t))⁻¹ := by
    intro t
    have h0 : x' (I t) ≠ 0 := by
      intro h0
      have := (hx (I t)).2
      rw [h0, field_val_agrees_with_phi z z.A.zero_mem] at this
      exact nonzero_determinant_implies_nonzero_entry_field_lifting_and_implicit_function kernel_nonzero t (by rw [← this]; exact map_zero z.φ)
    apply eq_inv_of_mul_eq_one_right
    rw [← (hx (I t)).2, field_val_agrees_with_phi z (hx (I t)).1, ← map_mul, ← map_one z.φ]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ h0)
  have complex_sign_to_zmod2 : z.val (cauchy_determinant x' v' I) = cauchy_determinant x v I := by
    rw [det_bound_divisibility, field_val_agrees_with_phi z M.det.2, RingHom.map_det]
    unfold cauchy_determinant
    congr 1
    ext s t
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M]
    rw [show (⟨v' s (I t) * (x' (I t))⁻¹, _⟩ : z.A) = ⟨v' s (I t), (boolean_component_weight s (I t)).1⟩ * ⟨(x' (I t))⁻¹, hinv t⟩ from rfl,
      map_mul, h_log_height_6, ← field_val_agrees_with_phi z (boolean_component_weight s (I t)).1, (boolean_component_weight s (I t)).2, div_eq_mul_inv]
  refine ⟨fun h0 => kernel_nonzero ?_, complex_sign_to_zmod2⟩
  rw [← complex_sign_to_zmod2, h0, field_val_agrees_with_phi z z.A.zero_mem]
  exact map_zero z.φ

private theorem arithmetic_invariant_congruence {F B B' ι ι' : Type} [Field F] [NumberField F] {j : B → F} {u : B → ι → F}
    {a : InfinitePlace F → B} {b : FinitePlace F → B} {j' : B' → F} {u' : B' → ι' → F} {a' : InfinitePlace F → B'}
    {b' : FinitePlace F → B'} (ha : ∀ w, j (a w) = j' (a' w)) (hb : ∀ w, j (b w) = j' (b' w))
    (hu : ∀ w : FinitePlace F, (∃ i, w (u (b w) i) ≠ 1) ↔ ∃ i, w (u' (b' w) i) ≠ 1) :
    height_sum_diophantine_approximation_framework_2_2 j u a b = height_sum_diophantine_approximation_framework_2_2 j' u' a' b' := by
  unfold height_sum_diophantine_approximation_framework_2_2
  congr 1
  · exact Finset.sum_congr rfl fun w _ => by rw [ha]
  · refine finsum_congr fun w => ?_
    rw [hb]
    congr 1
    classical
    exact if_congr (hu w) rfl rfl

private theorem property_preserved_under_equiv_field_lifting_and_implicit_function {α β F : Type} [Field F] [NumberField F] {e : ℕ} {r : ℝ} (E : α ≃ β)
    {t : β → F} (h : height_bound_exists_diophantine_approximation_framework_2 e r (t ∘ E)) : height_bound_exists_diophantine_approximation_framework_2 e r t := by
  obtain ⟨H, hH, total_coeff_degree, h_approx_bound_12, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h
  refine ⟨rename E H, ?_, (totalDegree_rename_le _ _).trans total_coeff_degree, fun d => ?_, ?_⟩
  · exact fun h0 => hH (rename_injective _ E.injective (h0.trans (map_zero _).symm))
  · have hd : (d.mapDomain E.symm).mapDomain E = d := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    rw [← hd, coeff_rename_mapDomain _ E.injective]
    exact h_approx_bound_12 _
  · rw [eval_rename]
    exact homogeneous_form_eval_diophantine_approximation_main_2

private theorem height_nonneg_height_reduction_main_theorem {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)


private theorem property_project_to_component {γ τ K F : Type} [CommRing K] [CommRing F] {c' : γ → K} {x' : τ → K} {c : γ → F}
    {x : τ → F} (h : zero_preserving_map (Sum.elim c' x') (Sum.elim c x)) : zero_preserving_map x' x := by
  intro f hf
  have := h (rename Sum.inr f) (by rwa [aeval_rename, Sum.elim_comp_inr])
  rwa [aeval_rename, Sum.elim_comp_inr] at this

private theorem main_transfer_theorem_parametrized_height_bounds_3 (h_tl_upper_bound : properties_algebraic_number_theory_minkowski) (G : ℕ → ℕ) (hG : good_function_structure_probabilistic_independence_bounds G) (hL : algebraic_independence_bounding.size_bound_class.entropy_admissibility G)
    (hSR : field_wronskian_bound G) (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (S : galois_descent_data_galois_descent_heights σ) (X : transcendence_data_diophantine_approximation_framework_2) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (v' : σ → σ ⊕ ν → X.K) (good_subring_structure : Fin X.s ≃ S.T)
    (K₀ : Type) [Field K₀] [CharZero K₀] (ι : K₀ →+* X.K) (shift_deriv : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀))
    (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ) (hcard : card (σ ⊕ ν) ≤ g) (hT : ∀ i, X.T i = x' (.inl (good_subring_structure i)))
    (hS : field_extension_data (G g) X (S.image_of_e_as_finset c' (x' ∘ .inl)) c' x')
    (boolean_component_weight : ∀ s l, bounded_dependence_with_constant (G^[5] g) (S.image_of_e_as_finset c' (x' ∘ .inl)) (v' s l))
    (left_kernel_of_one_minus_eps : ∀ I, bounded_dependence_with_constant (G^[5] g) (S.image_of_e_as_finset c' (x' ∘ .inl)) (cauchy_determinant x' v' I))
    (hfg : (⊤ : IntermediateField ℚ K₀).FG) (hx₀ : ι ∘ x₀ = x')
    (hfr : ∀ I : σ → σ ⊕ ν, ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (x₀ ∘ I ∘ e)) = cauchy_determinant x' v' I) :
    ∃ 𝒢 : Finset X.K, bounded_family_operations (G^[30] g) (S.image_of_e_as_finset c' (x' ∘ .inl)) 𝒢 ∧ (∀ s l, v' s l ∈ 𝒢) ∧
      ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
        ∀ (z : pointed_stalk_hom X.K F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), (∀ f ∈ 𝒢, f ∈ z.A) →
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) →
          (∀ s l, z.val (v' s l) = v s l) → algebraic_independence_bounding.height_bound_condition_height_bound_generator_system g x v → height_error_bound (G^[60] g') F ≤ ∑ l, ht (x l) →
          (∀ j, G^[60] g' * ht (c j) ≤ ∑ l, ht (x l)) →
          height_bound_exists_diophantine_approximation_framework_2 (G^[60] g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i) := by
  classical
  have h_pow_le_3 : G g ≤ G^[5] g := by simpa using iterate_monotone_in_exponent_height_bounds_transfer hG (show 1 ≤ 5 by norm_num) (le_refl g)
  have hx' : ∀ l, x' l = ι (x₀ l) := fun l => (congrFun hx₀ l).symm
  let B := {I : σ → σ ⊕ ν // cauchy_determinant x' v' I ≠ 0}
  let u : B → Fin (card σ) → K₀ := fun I => x₀ ∘ I.1 ∘ e
  have h_index_map_eq : ∀ a i, ι (u a i) = x' (a.1 (e i)) := fun a i => (hx' _).symm
  have h_cauchy_det_eq : ∀ a, ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a)) = cauchy_determinant x' v' a.1 := fun a => hfr a.1
  have hT₀ : X.T = ι ∘ fun i => x₀ (.inl (good_subring_structure i)) := funext fun i => by simp [hT, hx']
  have hnB : card σ + card B ≤ G^[5] g :=
    (card_sum_bound_by_iterate hG B (Fintype.card_subtype_le _) hcard).trans h_pow_le_3
  obtain ⟨h_full_equiv, h_gen_iterate, hrel⟩ := hSR (G^[5] g) X (S.U ⊕ S.T) S.γ (σ ⊕ ν) (S.image_of_e_as_finset c' (x' ∘ .inl)) c' x'
    (monotone_degree_field_lifting_and_implicit_function_4 hS h_pow_le_3) K₀ hfg ι (card σ) shift_deriv (fun i => x₀ (.inl (good_subring_structure i))) hT₀ B u hnB
    (fun a i => by rw [h_index_map_eq]; exact monotone_degree_field_lifting_and_implicit_function_3 (hS.size.2.1 _) h_pow_le_3)
    (fun a => ⟨fun h0 => a.2 (by rw [← h_cauchy_det_eq, h0, map_zero]), by rw [h_cauchy_det_eq]; exact left_kernel_of_one_minus_eps a.1⟩)
  let E : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := S.U ⊕ S.T, y := S.image_of_e_as_finset c' (x' ∘ .inl), indep := hS.indep }
  have h_bounded_dependence_4 : ∀ l, bounded_dependence_with_constant (G^[6] g) (S.image_of_e_as_finset c' (x' ∘ .inl)) (x' l)⁻¹ := by
    intro l
    have h := (hL.1 E (G g) (x' l) (x' l) (hS.size.2.1 l) (hS.size.2.1 l)).2.2.2.1
    exact monotone_degree_field_lifting_and_implicit_function_3 h (by simpa using iterate_monotone_in_exponent_height_bounds_transfer hG (show 2 ≤ 6 by norm_num) (le_refl g))
  refine ⟨h_full_equiv ∪ (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2) ∪ Finset.univ.image fun l => (x' l)⁻¹,
    ⟨?_, ?_⟩, fun s l => ?_, ?_⟩
  · have hs : card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
    have h1 := Finset.card_union_le (h_full_equiv ∪ Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
      (Finset.univ.image fun l => (x' l)⁻¹)
    have h2 := Finset.card_union_le h_full_equiv (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
    have h3 := Finset.card_image_le (s := (Finset.univ : Finset (σ × (σ ⊕ ν)))) (f := fun p => v' p.1 p.2)
    have h4 := Finset.card_image_le (s := (Finset.univ : Finset (σ ⊕ ν))) (f := fun l => (x' l)⁻¹)
    rw [Finset.card_univ, Fintype.card_prod] at h3
    rw [Finset.card_univ] at h4
    have h5 : card σ * card (σ ⊕ ν) + card (σ ⊕ ν) ≤ g * g + 2 * g :=
      by nlinarith [Nat.mul_le_mul hs hcard]
    have reduction_coordinate_height_dichotomy : g * g + 2 * g ≤ G^[6] g :=
      (growth_lower_bound_field_lifting_and_implicit_function hG g).trans (by  simpa using iterate_monotone_in_exponent_height_bounds_transfer hG (show 1 ≤ 6 by norm_num) (le_refl g))
    have h7 : h_full_equiv.card ≤ G^[6] g := by
      have := h_gen_iterate.1
      rwa [← Function.iterate_succ_apply' G 5] at this
    have z_sub_x_ne_zero : 2 * G^[6] g ≤ G^[7] g := lift_growth_at_least_2b hG 6 g
    have h_sub_ne_zero : G^[7] g ≤ G^[30] g := iterate_monotone_in_exponent_height_bounds_transfer hG (by norm_num) le_rfl
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with (hf | ⟨p, rfl⟩) | ⟨l, rfl⟩
    · have := h_gen_iterate.2 f hf
      rw [← Function.iterate_succ_apply' G 5] at this
      exact monotone_degree_field_lifting_and_implicit_function_3 this (iterate_monotone_in_exponent_height_bounds_transfer hG (by norm_num) le_rfl)
    · exact monotone_degree_field_lifting_and_implicit_function_3 (boolean_component_weight p.1 p.2) (iterate_monotone_in_exponent_height_bounds_transfer hG (by norm_num) le_rfl)
    · exact monotone_degree_field_lifting_and_implicit_function_3 (h_bounded_dependence_4 l) (iterate_monotone_in_exponent_height_bounds_transfer hG (by norm_num) le_rfl)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, l), Finset.mem_univ _, rfl⟩))
  intro F _ _ g' r hg' hr z x v c h𝒢 hx hc h_mul_self_sqrt v_continuous_on hdisc hcj
  obtain ⟨a₀, b₀, ha₀, hb₀, hlt⟩ := v_continuous_on
  have h_mem_span_singleton : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l := fun s l =>
    ⟨h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, l), Finset.mem_univ _, rfl⟩))),
      h_mul_self_sqrt s l⟩
  have hinv : ∀ l, (x' l)⁻¹ ∈ z.A := fun l =>
    h𝒢 _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))
  have key : ∀ I, cauchy_determinant x v I ≠ 0 → cauchy_determinant x' v' I ≠ 0 ∧ z.val (cauchy_determinant x' v' I) = cauchy_determinant x v I :=
    fun I hI => determinant_preservation_under_embedding z hx h_mem_span_singleton (fun t => hinv _) hI
  let a : InfinitePlace F → B := fun w => ⟨a₀ w, (key _ (ha₀ w)).1⟩
  let b : FinitePlace F → B := fun w => ⟨b₀ w, (key _ (hb₀ w)).1⟩
  set J := ∑ l, ht (x l) with def_j_eq
  have bilinear_form_sub_left : height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u β)))) (fun β i => z.val (ι (u β i))) a b =
      height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a₀ b₀ := by
    refine arithmetic_invariant_congruence (fun w => ?_) (fun w => ?_) (fun w => ?_)
    · rw [h_cauchy_det_eq]; exact (key _ (ha₀ w)).2
    · rw [h_cauchy_det_eq]; exact (key _ (hb₀ w)).2
    · simp only [h_index_map_eq, (hx _).2]
      exact ⟨fun ⟨i, h⟩ => ⟨e i, h⟩, fun ⟨s, h⟩ => ⟨e.symm s, by simpa using h⟩⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL₁ : (finrank ℚ F : ℝ) * J = ∑ l, logHeight₁ (x l) := by
    rw [def_j_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by unfold ht; field_simp
  have h_sum_nonneg_2 : 0 ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have entropy_bound_2 : (g : ℝ) ≤ G^[5] g := by exact_mod_cast iterate_growth_lower_bound_field_lifting_and_implicit_function hG 5 g
  have hineq : ∀ fs : ℝ, (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) < fs →
      (finrank ℚ F : ℝ) * J ≤ ((G^[5] g : ℕ) + 1 : ℝ) * fs := by
    intro fs fs_decompose
    have hg1 : (0 : ℝ) < g + 1 := by positivity
    have hpos : 0 < fs := lt_of_le_of_lt (by positivity) fs_decompose
    rw [hL₁]
    have : ∑ l, logHeight₁ (x l) < (g + 1) * fs := by
      rw [one_div, inv_mul_lt_iff₀ hg1] at fs_decompose
      exact fs_decompose
    nlinarith
  have j_nonneg : 0 ≤ J := Finset.sum_nonneg fun l _ => height_nonneg_height_reduction_main_theorem _
  have finrank_pos_5 : 0 < r := by
    by_contra h
    replace h := not_lt.mp h
    have : (g' : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_iter_bound : (G (G^[6] g') : ℝ) ≤ G^[60] g' := by
    rw [← Function.iterate_succ_apply' G 6]
    exact_mod_cast iterate_monotone_in_exponent_height_bounds_transfer hG (by norm_num) le_rfl
  have h_alg_extension_eq := hrel F (G^[6] g') r ?_ ?_ z J (fun f hf => h𝒢 f (Finset.mem_union_left _ (Finset.mem_union_left _ hf)))
    (((h_tl_upper_bound F).2.1 _ _ (by exact_mod_cast h_iter_bound)).trans hdisc)
    (fun j => by rw [(hc j).2]; exact (mul_le_mul_of_nonneg_right h_iter_bound (height_nonneg_height_reduction_main_theorem _)).trans (hcj j))
    (fun l => by rw [(hx l).2]; exact Finset.single_le_sum (fun i _ => height_nonneg_height_reduction_main_theorem (x i)) (Finset.mem_univ l))
    a b (by rw [bilinear_form_sub_left]; exact_mod_cast hineq _ hlt)
  · have eval_nonzero_3 : (fun i => z.val (X.T i)) = (fun i : S.T => x (.inl i)) ∘ good_subring_structure :=
      funext fun i => by rw [hT]; exact (hx _).2
    rw [eval_nonzero_3, ← Function.iterate_succ_apply' G 5] at h_alg_extension_eq
    obtain ⟨H, hH, total_coeff_degree, h_approx_bound_12, homogeneous_form_eval_diophantine_approximation_main_2⟩ := property_preserved_under_equiv_field_lifting_and_implicit_function good_subring_structure h_alg_extension_eq
    exact ⟨H, hH, total_coeff_degree.trans (iterate_monotone_in_exponent_height_bounds_transfer hG (by norm_num) le_rfl), h_approx_bound_12, homogeneous_form_eval_diophantine_approximation_main_2⟩
  · exact iterate_monotone_in_exponent_height_bounds_transfer hG (by norm_num) hg'
  · have h1 : (g' : ℝ) ≤ G^[6] g' := by exact_mod_cast iterate_growth_lower_bound_field_lifting_and_implicit_function hG 6 g'
    nlinarith


theorem field_main_result_instance : lift_preserves_field_property_alt := by
  intro h_tl_upper_bound h_equivariant_perm G G' hL intro_hypothesis_2 a_mem_q h_fiber_count h_meromorphic_entries hSR g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c hT h_extra_17 hV hdisc hc
  have hG := hL.1
  obtain ⟨X, c', x', good_subring_structure, h_norm_le_t, h_intro_68, hSp, h_delta_bound_4⟩ := h_fiber_count g σ ν F ρ S x v c hcard hρ hS hT h_extra_17
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · exact .inl (comm_ring_property_monotone_degree (algebraic_independence_descent_holds G hG intro_hypothesis_2 g σ ν F S X c' x' c x h_intro_68 hSp hind)
      (lift_iterate_bound_parametrized_height_bounds_3_2 hL (by norm_num) g))
  obtain ⟨v', hT', hv', left_kernel_of_one_minus_eps⟩ := implicit_function_solution_existence_instance G hG intro_hypothesis_2 a_mem_q g σ ν ρ S X c' x' hcard hρ h_intro_68 h_delta_bound_4
    (jacobian_nondegeneracy_transfer_theorem σ ν X.K F ρ x' x (property_project_to_component hSp) hT.2.1)
  obtain ⟨K₀, _, _, ι, shift_deriv, x₀, e, hFG, h_coord_eq, det_ratio_eq⟩ := char_zero_lifting_with_derivations_main solution_uniqueness_field_lifting_and_implicit_function_3 h_equivariant_perm σ ν X.K ρ x' v' hT' hind
  obtain ⟨𝒢, h_extra_23, h_g_prop_2, hrel⟩ :=
    main_transfer_theorem_parametrized_height_bounds_3 h_tl_upper_bound G hG intro_hypothesis_2 hSR g σ ν S X c' x' v' good_subring_structure K₀ ι shift_deriv x₀ e hcard h_norm_le_t h_intro_68 hv' left_kernel_of_one_minus_eps hFG h_coord_eq det_ratio_eq
  rcases approximation_or_embedding_existence_alias G hG intro_hypothesis_2 h_meromorphic_entries g σ ν S X c' x' 𝒢 h_intro_68 h_extra_23 F c x hSp with hE | ⟨z, h_z_mem, coeff_complex_height_bound, hzx⟩
  · exact .inr (.inl (comm_ring_property_monotone_degree hE (lift_iterate_bound_parametrized_height_bounds_3_2 hL (by norm_num) g)))
  have complex_sign_to_zmod2 := field_solution_compatibility_under_embedding solution_uniqueness_field_lifting_and_implicit_function_3 σ ν X.K F ρ z x' v' x v hT' hT hzx fun s l => h_z_mem _ (h_g_prop_2 s l)
  have hle : G^[60] g' ≤ G' g' := lift_iterate_bound_parametrized_height_bounds_3_2 hL (by norm_num) g'
  refine .inr (.inr (field_property_monotone_degree (hrel F g' r hg' hr z x v c h_z_mem hzx coeff_complex_height_bound complex_sign_to_zmod2 hV ?_ ?_)
    (lift_iterate_bound_parametrized_height_bounds_3_2 hL (by norm_num) g)))
  · exact ((h_tl_upper_bound F).2.1 _ _ hle).trans hdisc
  · exact fun j => (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (height_nonneg_height_reduction_main_theorem _)).trans (hc j)

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
