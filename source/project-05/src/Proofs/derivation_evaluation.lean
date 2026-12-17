module
public import Proofs.valuation_dominance_properties
public import Proofs.derivation_field_extension
public import Proofs.partial_derivative_vanishing
public import Proofs.partial_derivatives_independence
public import Proofs.span_dual_characterization
public import Proofs.algebraic_specialization

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.def_main_prop_7
open MvPolynomial

theorem span_extension_along_field_extension {E K : Type} [Field E] [Field K] [Algebra E K] {g m p : ℕ}
    (e : Fin m → Fin g → E) (lam : Fin p → Fin g → E)
    (h_radius_bound_3 : ∀ t : Fin g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e))
    (t : Fin g → K) (ht : ∀ i, ∑ a, lam i a • t a = 0) :
    t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := by
  classical
  obtain ⟨p', h_poly_witness, h_norm_pos_2⟩ := main_implications_chain.dual_characterization_of_span (K := K) e
  refine (h_norm_pos_2 t).1 fun i' => ?_
  let morphism_data_spectral_diophantine_framework : Fin p → (Fin g → E) →ₗ[E] E := fun i => ∑ a, lam i a • LinearMap.proj a
  let cyclotomic_field_class : (Fin g → E) →ₗ[E] E := ∑ a, h_poly_witness i' a • LinearMap.proj a
  have existence_of_differentiable_determinant_function : ⨅ i, LinearMap.ker (morphism_data_spectral_diophantine_framework i) ≤ LinearMap.ker cyclotomic_field_class := by
    intro s hs
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hs ⊢
    have hs' : ∀ i, ∑ a, lam i a * s a = 0 := fun i => by simpa [morphism_data_spectral_diophantine_framework] using hs i
    have hK := (h_norm_pos_2 fun a => algebraMap E K (s a)).2 (main_implications_chain.algebra_map_preserves_span (h_radius_bound_3 s hs')) i'
    simp only [Algebra.smul_def, ← map_mul, ← map_sum] at hK
    simpa [cyclotomic_field_class] using (algebraMap E K).injective (hK.trans (map_zero _).symm)
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (mem_span_of_iInf_ker_le_ker existence_of_differentiable_determinant_function)
  have h_deg : ∀ a, h_poly_witness i' a = ∑ i, μ i * lam i a := by
    intro a
    have := congrArg (fun F : (Fin g → E) →ₗ[E] E => F (Pi.single a 1)) hμ
    simpa [cyclotomic_field_class, morphism_data_spectral_diophantine_framework, Pi.single_apply] using this.symm
  simp_rw [h_deg, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.smul_sum, ht]

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}

theorem derivation_sum_expansion {E L : Type} [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] (lam : Fin ω.g → E) (o : Fin (r + 1)) (x : Fin (r + 1) → L) (D : L → L) :
    ∑ a, lam a • ω.gen_element_of_index_schanuel_main_existence a o x D = ∑ l, (∑ a, lam a • aeval x (ω.c a o l)) * D (x l) := by
  simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, Finset.smul_sum, Finset.sum_mul, smul_mul_assoc]
  exact Finset.sum_comm

theorem algebra_map_preserves_order {L L' : Type} [Field L] [Field L'] [Algebra k L] [Algebra k L'] (f : L →ₐ[k] L')
    {o : Fin (r + 1)} {x : Fin (r + 1) → L} (h : ω.base_point_condition o x) : ω.base_point_condition o fun l => f (x l) :=
  ⟨h.1, show f (x o) = 1 by rw [h.2.1, map_one], fun i => by rw [tensor_product_transcendence_degree.aeval_alg_hom_commute, h.2.2 i, map_zero]⟩

theorem derivation_commutes_with_embedding_derivation_evaluation_and_partial_derivatives {L L' : Type} [Field L] [Field L'] [Algebra k L] [Algebra k L'] (f : L →ₐ[k] L')
    (a : Fin ω.g) (o : Fin (r + 1)) (x : Fin (r + 1) → L) (D : L → L) (D' : L' → L')
    (h : ∀ l, D' (f (x l)) = f (D (x l))) : ω.gen_element_of_index_schanuel_main_existence a o (fun l => f (x l)) D' = f (ω.gen_element_of_index_schanuel_main_existence a o x D) := by
  simp only [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, h, tensor_product_transcendence_degree.aeval_alg_hom_commute, map_sum, map_mul]

def derivation_eval_linear_map_derivation_evaluation_and_partial_derivatives {E L : Type} [Field E] [Field L] [Algebra E L] (x : L) : Derivation E L L →ₗ[L] L where
  toFun D := D x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem derivation_evaluation_equals_apply {E L : Type} [Field E] [Field L] [Algebra E L] (x : L) (D : Derivation E L L) :
    derivation_eval_linear_map_derivation_evaluation_and_partial_derivatives x D = D x := rfl

theorem sum_derivation_apply {E L : Type} [Field E] [Field L] [Algebra E L] {m : ℕ} (c : Fin m → L)
    (D : Fin m → Derivation E L L) (x : L) : (∑ j, c j • D j) x = ∑ j, c j * D j x := by
  rw [← derivation_evaluation_equals_apply, map_sum]
  rfl

theorem derivation_relation_preserved_under_alg_hom {E K K₂ : Type} [Field E] [CharZero E] [Field K] [Field K₂] [Algebra k E]
    [Algebra E K] [Algebra k K] [IsScalarTower k E K] [Algebra E K₂] [Algebra k K₂] [IsScalarTower k E K₂]
    (i' : K →ₐ[E] K₂) (lam : Fin ω.g → E) {o : Fin (r + 1)} {β : Fin (r + 1) → K}
    (h1 : ∀ D : Derivation E K K, ∑ a, lam a • ω.gen_element_of_index_schanuel_main_existence a o β D = 0) (D : Derivation E K₂ K₂) :
    ∑ a, lam a • ω.gen_element_of_index_schanuel_main_existence a o (fun l => i' (β l)) D = 0 := by
  obtain ⟨h, -, derivation_vanishing_2⟩ := derivation_preservation_under_subalgebra_extension (E := E) β
  have is_unit_preserved_under_ring_map : ∀ q : MvPolynomial (Fin (r + 1)) k, aeval (fun l => i' (β l)) q = i' (aeval β q) := fun q =>
    tensor_product_transcendence_degree.aeval_alg_hom_commute (i'.restrictScalars k) β q
  let a : Fin (r + 1) → (⊤ : Subalgebra E K) := fun l => ⟨∑ a, lam a • aeval β (ω.c a o l), trivial⟩
  have ha : ∀ D₀ : Derivation E K K, ∑ l, (a l : K) * D₀ (β l) = 0 := fun D₀ =>
    (derivation_sum_expansion lam o β D₀).symm.trans (h1 D₀)
  have := derivation_vanishing_2 ⊤ (fun _ => trivial) (fun _ => trivial) a ha K₂ (i'.comp Subalgebra.topEquiv.toAlgHom) D
  rw [derivation_sum_expansion]
  simpa [a, is_unit_preserved_under_ring_map, map_sum] using this

theorem ideal_sheaf_cross_expression {E K₂ : Type} [Field E] [Field K₂] [Algebra k E] [Algebra k K₂] [Algebra E K₂]
    [IsScalarTower k E K₂] {m p m' : ℕ} (e : Fin m → Fin ω.g → E) (lam : Fin p → Fin ω.g → E)
    (h_radius_bound_3 : ∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e))
    (o' : Fin (r + 1)) (z' : Fin (r + 1) → K₂) (σ : Fin m' → Fin (r + 1)) (D' : Fin m → Derivation E K₂ K₂)
    (existence_of_differentiable_determinant_function : ∀ D : Derivation E K₂ K₂, (∀ a, ω.gen_element_of_index_schanuel_main_existence a o' z' D = 0) → ∀ l, D (z' l) = 0)
    (h_v_in_z : ∀ j a, ω.gen_element_of_index_schanuel_main_existence a o' z' (D' j) = -algebraMap E K₂ (e j a))
    (hσ : ∀ α : Fin m → K₂, (∀ s, ∑ j, α j * D' j (z' (σ s)) = 0) → ∀ l, ∑ j, α j * D' j (z' l) = 0)
    (l : Fin (r + 1)) :
    ∃ (A : Fin p → K₂) (B : Fin m' → K₂), ∀ D : Derivation E K₂ K₂,
      D (z' l) = ∑ j, A j * ∑ a, lam j a • ω.gen_element_of_index_schanuel_main_existence a o' z' D + ∑ s, B s * D (z' (σ s)) := by
  classical
  let shifted_component_additive_combinatorics_sieve : Fin ω.g → Derivation E K₂ K₂ →ₗ[K₂] K₂ := fun a => ∑ l, aeval z' (ω.c a o' l) • derivation_eval_linear_map_derivation_evaluation_and_partial_derivatives (z' l)
  have h_sieve_eq_eval : ∀ a D, shifted_component_additive_combinatorics_sieve a D = ω.gen_element_of_index_schanuel_main_existence a o' z' D := fun a D => by
    simp [shifted_component_additive_combinatorics_sieve, derivation_evaluation_equals_apply, gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, smul_eq_mul]
  let θ : Fin p → Derivation E K₂ K₂ →ₗ[K₂] K₂ := fun j => ∑ a, algebraMap E K₂ (lam j a) • shifted_component_additive_combinatorics_sieve a
  have hθ : ∀ j D, θ j D = ∑ a, lam j a • ω.gen_element_of_index_schanuel_main_existence a o' z' D := fun j D => by
    simp [θ, h_sieve_eq_eval, Algebra.smul_def]
  let morphism_data_spectral_diophantine_framework : Fin p ⊕ Fin m' → Derivation E K₂ K₂ →ₗ[K₂] K₂ := Sum.elim θ fun s => derivation_eval_linear_map_derivation_evaluation_and_partial_derivatives (z' (σ s))
  have key : derivation_eval_linear_map_derivation_evaluation_and_partial_derivatives (z' l) ∈ Submodule.span K₂ (Set.range morphism_data_spectral_diophantine_framework) := by
    refine mem_span_of_iInf_ker_le_ker fun D hD => ?_
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hD
    have h_tensor_sum_zero : ∀ j, ∑ a, lam j a • ω.gen_element_of_index_schanuel_main_existence a o' z' D = 0 := fun j => (hθ j D).symm.trans (hD (Sum.inl j))
    obtain ⟨α', hα'⟩ := (Submodule.mem_span_range_iff_exists_fun K₂).1
      (span_extension_along_field_extension e lam h_radius_bound_3 (fun a => ω.gen_element_of_index_schanuel_main_existence a o' z' D) h_tensor_sum_zero)
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ l, D (z' l) + ∑ j, α' j * D' j (z' l) = 0 := by
      have hk := existence_of_differentiable_determinant_function (D + ∑ j, α' j • D' j) fun a => by
        rw [← h_sieve_eq_eval a, map_add, map_sum]
        simp only [map_smul]
        simp only [h_sieve_eq_eval, h_v_in_z, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
        have h3 := congrFun hα' a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
        rw [← h3, add_neg_cancel]
      intro l
      have h := hk l
      rwa [Derivation.add_apply, sum_derivation_apply] at h
    have hs : ∀ s, ∑ j, α' j * D' j (z' (σ s)) = 0 := fun s => by
      have h := house_zero_eq_zero_house_function_and_theta_polynomials (σ s)
      rwa [show D (z' (σ s)) = 0 from hD (Sum.inr s), zero_add] at h
    rw [LinearMap.mem_ker, derivation_evaluation_equals_apply]
    have h := house_zero_eq_zero_house_function_and_theta_polynomials l
    rwa [hσ α' hs l, add_zero] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K₂).1 key
  refine ⟨fun j => c (Sum.inl j), fun s => c (Sum.inr s), fun D => ?_⟩
  have reduction_coordinate_height_dichotomy := congrArg (fun F : Derivation E K₂ K₂ →ₗ[K₂] K₂ => F D) hc
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Fintype.sum_sum_type, morphism_data_spectral_diophantine_framework,
    Sum.elim_inl, Sum.elim_inr, hθ, derivation_evaluation_equals_apply, smul_eq_mul] at reduction_coordinate_height_dichotomy
  exact reduction_coordinate_height_dichotomy.symm

theorem surj_units_and_elements (hρ : aeval_scaling_coefficients ρ) (G : ω.group_structure_data) (homogeneous_submodule_as_span : ω.derivation_vanishing_property_good_points_derivations)
    {E K K₀ : Type} [Field E] [IsAlgClosed E] [CharZero E] [Field K] [Field K₀] [Algebra k E] [Algebra E K]
    [Algebra k K] [IsScalarTower k E K] [Algebra E K₀] [Algebra k K₀] [IsScalarTower k E K₀]
    {m p : ℕ} (e : Fin m → Fin ω.g → E) (lam : Fin p → Fin ω.g → E)
    (h_radius_bound_3 : ∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e))
    {o : Fin (r + 1)} {β : Fin (r + 1) → K} (hβ : ω.base_point_condition o β)
    (h1 : ∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o β D = 0)
    (h2 : ∀ j, ∃ D : Derivation E K K, ∀ a, ω.gen_element_of_index_schanuel_main_existence a o β D = algebraMap E K (e j a))
    {orthogonal_pair_l : Fin (r + 1)} {ζ : Fin (r + 1) → K₀} (hζ : ω.base_point_condition orthogonal_pair_l ζ) :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra k K₂) (_ : Algebra E K₂) (_ : IsScalarTower k E K₂)
      (i : K₀ →ₐ[E] K₂) (β₂ z' : Fin (r + 1) → K₂) (o' : Fin (r + 1)) (j₀ : Fin G.n) (m' : ℕ)
      (σ : Fin m' → Fin (r + 1)) (A : Fin (r + 1) → Fin p → K₂) (B : Fin (r + 1) → Fin m' → K₂),
      ω.base_point_condition o β₂ ∧ ω.base_point_condition o' z' ∧
      (∀ (D : Derivation E K₂ K₂) i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o β₂ D = 0) ∧
      aeval (Sum.elim (fun l => i (ζ l)) β₂) (G.law j₀ o') ≠ 0 ∧
      (∀ l, z' l * aeval (Sum.elim (fun l => i (ζ l)) β₂) (G.law j₀ o') =
        aeval (Sum.elim (fun l => i (ζ l)) β₂) (G.law j₀ l)) ∧
      Function.Injective (eval₂Hom (i : K₀ →+* K₂) fun s => z' (σ s)) ∧
      ∀ (D : Derivation E K₂ K₂) l, D (z' l) =
        ∑ i, A l i * ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o' z' D + ∑ s, B l s * D (z' (σ s)) := by
  classical
  obtain ⟨K₂, _, _, _, _, i, i', group_morphism_eq_of_hom_eq⟩ := derivation_extension_to_common_field k E K₀ K
  choose degree_bound_with_growth h_deriv_bound_4 using h2
  choose D' disc_ne_zero derivation_eq using fun j => group_morphism_eq_of_hom_eq (degree_bound_with_growth j)
  set ζ₂ : Fin (r + 1) → K₂ := fun l => i (ζ l)
  set β₂ : Fin (r + 1) → K₂ := fun l => i' (β l)
  have hζ₂ : ω.base_point_condition orthogonal_pair_l ζ₂ := algebra_map_preserves_order (i.restrictScalars k) hζ
  have h_remaining_20 : ω.base_point_condition o β₂ := algebra_map_preserves_order (i'.restrictScalars k) hβ
  have hB : ∀ (D : Derivation E K₂ K₂) j, ∑ a, lam j a • ω.gen_element_of_index_schanuel_main_existence a o β₂ D = 0 := fun D j =>
    derivation_relation_preserved_under_alg_hom i' (lam j) (h1 · j) D
  have hint : ∀ {o : Fin (r + 1)} {x : Fin (r + 1) → K₂}, ω.base_point_condition o x → has_empty_index ω.Λ x :=
    fun h => ⟨_, h.1, by rw [h.2.1]; exact one_ne_zero⟩
  obtain ⟨h_common_zero, h_poly_cond⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ hζ₂.2.2 (hint hζ₂)
  obtain ⟨PB, theta_in_nonunits⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (ω := ω) hρ h_remaining_20.2.2 (hint h_remaining_20)
  obtain ⟨j₀, l₀, kernel_nonzero⟩ := G.complete K₂ h_common_zero PB ζ₂ β₂ h_poly_cond theta_in_nonunits
  set lv : Fin (r + 1) → K₂ := fun l => aeval (Sum.elim ζ₂ β₂) (G.law j₀ l)
  have hsub : ((G.group K₂).sub h_common_zero PB).compatibility_condition_extension_data_boundedness lv := G.sound K₂ h_common_zero PB ζ₂ β₂ h_poly_cond theta_in_nonunits j₀ l₀ kernel_nonzero
  obtain ⟨o', h_nonvanishing_9, ho'⟩ := hsub.representative_satisfies_nonvanishing_condition
  set z' : Fin (r + 1) → K₂ := (lv o')⁻¹ • lv
  have compatibility_bounded : ((G.group K₂).sub h_common_zero PB).compatibility_condition_extension_data_boundedness z' := hsub.smul (inv_ne_zero ho')
  have h_witness_27 : ω.base_point_condition o' z' := ⟨h_nonvanishing_9, by simp [z', ho'], compatibility_bounded.system_aeval_vanishing hρ⟩
  have hinv : ∀ (D : Derivation E K₂ K₂) a, ω.gen_element_of_index_schanuel_main_existence a o' z' D = ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l ζ₂ D - ω.gen_element_of_index_schanuel_main_existence a o β₂ D :=
    fun D a => G.invariant K₂ h_common_zero PB ζ₂ β₂ z' orthogonal_pair_l o o' h_poly_cond theta_in_nonunits compatibility_bounded hζ₂ h_remaining_20 h_witness_27 a (D.restrictScalars k)
  have h_v_in_z : ∀ j a, ω.gen_element_of_index_schanuel_main_existence a o' z' (D' j) = -algebraMap E K₂ (e j a) := by
    intro j a
    have boolean_component_weight := derivation_commutes_with_embedding_derivation_evaluation_and_partial_derivatives (ω := ω) (i'.restrictScalars k) a o β (degree_bound_with_growth j) (D' j) (fun l => derivation_eq j (β l))
    rw [h_deriv_bound_4] at boolean_component_weight
    rw [hinv, show ω.gen_element_of_index_schanuel_main_existence a o β₂ (D' j) = _ from boolean_component_weight.trans (i'.commutes _)]
    simp [gluing_data_structure_derivation_height_main.gen_element_of_index_schanuel_main_existence, ζ₂, disc_ne_zero]
  let algebraic_structure_data_centralizer_adjoin_approximation : Matrix (Fin m) (Fin (r + 1)) K₂ := fun j l => D' j (z' l)
  obtain ⟨m', ev, σ, h_ev_prop, hδ, h_bound_73⟩ :=
    derivation_extension_and_kernel_structure.submodule_dual_basis_decomposition (LinearMap.range (Matrix.vecMulLinear algebraic_structure_data_centralizer_adjoin_approximation))
  choose α hα using fun s => LinearMap.mem_range.1 (h_ev_prop s)
  let D'' : Fin m' → Derivation E K₂ K₂ := fun s => ∑ j, α s j • D' j
  have h_eval_eq_4 : ∀ s l, D'' s (z' l) = ev s l := by
    intro s l
    rw [← hα s, sum_derivation_apply]
    rfl
  have dd_zero_at_ia : ∀ s a, D'' s (i a) = 0 := by
    intro s a
    simp [D'', sum_derivation_apply, disc_ne_zero]
  have hinj : Function.Injective (eval₂Hom (i : K₀ →+* K₂) fun s => z' (σ s)) :=
    eval2Hom_injective_under_derivations i _ D'' dd_zero_at_ia fun s s' => by rw [h_eval_eq_4]; exact hδ s s'
  have hσ : ∀ α : Fin m → K₂, (∀ s, ∑ j, α j * D' j (z' (σ s)) = 0) → ∀ l, ∑ j, α j * D' j (z' l) = 0 := by
    intro α hs l
    have h5 := h_bound_73 (Matrix.vecMulLinear algebraic_structure_data_centralizer_adjoin_approximation α) ⟨α, rfl⟩
    have h0 : ∀ s, Matrix.vecMulLinear algebraic_structure_data_centralizer_adjoin_approximation α (σ s) = 0 := hs
    simp only [h0, zero_smul, Finset.sum_const_zero] at h5
    exact congrFun h5 l
  choose A B hAB using ideal_sheaf_cross_expression e lam h_radius_bound_3 o' z' σ D'
    (fun D h l => homogeneous_submodule_as_span K₂ o' z' h_witness_27 (D.restrictScalars k) h l) h_v_in_z hσ
  refine ⟨K₂, inferInstance, inferInstance, inferInstance, inferInstance, i, β₂, z', o', j₀, m', σ,
    A, B, h_remaining_20, h_witness_27, hB, ho', fun l => ?_, hinj, fun D l => hAB l D⟩
  show (lv o')⁻¹ * lv l * lv o' = lv l
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ ho', one_mul]

end valuation_height_bounds_4.derivation_height_main.def_main_prop_7
