module
public import Proofs.roth_height_derivations
public import Proofs.recurrence_cost_monotonicity

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem.valuation_derivation_germ_bounds
open Matrix Height bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup
open Fintype (card)

section Values
variable {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F)

private theorem maps_to_val_eq {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [bounded_height_framework.V.pointed_stalk_hom.val, hx]

theorem add_preserves_val {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [maps_to_val_eq z hx, maps_to_val_eq z hy, maps_to_val_eq z (add_mem hx hy), ← map_add]
  rfl

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [maps_to_val_eq z hx, maps_to_val_eq z hy, maps_to_val_eq z (mul_mem hx hy), ← map_mul]
  rfl

private theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations : z.val 0 = 0 := by
  rw [maps_to_val_eq z z.A.zero_mem]
  exact map_zero z.φ

private theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations : z.val 1 = 1 := by
  rw [maps_to_val_eq z z.A.one_mem]
  exact map_one z.φ

theorem valuation_preserves_finite_sum {σ : Type} (s : Finset σ) (x : σ → K) (hx : ∀ i ∈ s, x i ∈ z.A) :
    z.val (∑ i ∈ s, x i) = ∑ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      add_preserves_val z (hx i (Finset.mem_insert_self i s)) (z.A.sum_mem fun j hj => hx j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hx j (Finset.mem_insert_of_mem hj)]

theorem val_inverse {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h : z.val x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h (valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations z)
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hx hx', mul_inv_cancel₀ hx0, valuation_maps_one_to_one_valuation_ring_hom_and_derivations z]
end Values

private theorem valuation_map_div (𝒢 : Germ ℚ) {x y : 𝒢.K} (hx : x ∈ 𝒢.z.A) (hy : y ∈ 𝒢.z.A) (h : 𝒢.z.val y ≠ 0) :
    x / y ∈ 𝒢.z.A ∧ 𝒢.z.val (x / y) = 𝒢.z.val x / 𝒢.z.val y := by
  have hy' := 𝒢.isLocal y hy h
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨mul_mem hx hy', by rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations _ hx hy', val_inverse _ hy hy' h]⟩

private theorem sum_derivations_eval {K σ : Type} [Field K] [CharZero K] (s : Finset σ) (c : σ → K)
    (w : σ → Derivation ℚ K K) (x : K) : (∑ k ∈ s, c k • w k) x = ∑ k ∈ s, c k * w k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]

variable {𝒢 𝒢' : Germ ℚ} (ε : 𝒢.ramification_data_heights_valuations_kahler 𝒢')

theorem embedding_preserves_valuation {y : 𝒢.K} (hy : y ∈ 𝒢.z.A) : ε.j y ∈ 𝒢'.z.A ∧ 𝒢'.z.val (ε.j y) = 𝒢.z.val y := by
  obtain ⟨h₁, h₂⟩ := ε.val y hy
  exact ⟨h₁, by simpa using h₂⟩

variable {a X L r : ℕ} {ι : Type} [Fintype ι] {n : ℕ} (f : ι → 𝒢.K) (I : Fin r → ι) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K)
  (v' : Fin r ⊕ Fin n → Derivation ℚ 𝒢'.K 𝒢'.K)

private theorem valuation_of_ratio_in_valuation_ring (hr_applied : germ_closure_properties_height_bound_roth_theorem_2) (hR : 𝒢.valuation_compatibility_state_machine_expansion a X L 2) (boolean_component_weight : 𝒢.independent_pair_structure X L v) (hf : 𝒢.galois_divisor_group a X L f)
    (k : Fin r) (l : ι) :
    v k (f l) / f l ∈ 𝒢.z.A ∧ 𝒢.z.val (v k (f l) / f l) = 𝒢.z.val (v k (f l)) / 𝒢.z.val (f l) :=
  valuation_map_div 𝒢 ((hr_applied ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (v k) hR (hf.2 l).1 (boolean_component_weight.2 k)).1 (hf.2 l).1.1 (hf.2 l).2

omit [Fintype ι] in
private theorem lifted_matrix_equals_mapMatrix (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) :
    (Matrix.of fun k b => v' (.inl k) (ε.j (f (I b))) / ε.j (f (I b))) =
      ε.j.mapMatrix (Matrix.of fun k b => v k (f (I b)) / f (I b)) := by
  ext k b
  simp [hlift, map_div₀]

private theorem original_matrix_det_nonzero (hr_applied : germ_closure_properties_height_bound_roth_theorem_2) (hR : 𝒢.valuation_compatibility_state_machine_expansion a X L 2) (boolean_component_weight : 𝒢.independent_pair_structure X L v)
    (hf : 𝒢.galois_divisor_group a X L f) (det_bound_divisibility : (scaled_submatrix (𝒢.z.val ∘ f) (𝒢.prodLift_x v f) I).det ≠ 0) :
    (Matrix.of fun k b => v k (f (I b)) / f (I b)).det ≠ 0 := by
  have hm := fun k b => valuation_of_ratio_in_valuation_ring f v hr_applied hR boolean_component_weight hf k (I b)
  let N : Matrix (Fin r) (Fin r) 𝒢.z.A := Matrix.of fun k b => ⟨_, (hm k b).1⟩
  have h₁ : (Matrix.of fun k b => v k (f (I b)) / f (I b)) = 𝒢.z.A.subtype.mapMatrix N := by
    ext k b
    rfl
  have h₂ : scaled_submatrix (𝒢.z.val ∘ f) (𝒢.prodLift_x v f) I = 𝒢.z.φ.mapMatrix N := by
    ext k b
    simp only [scaled_submatrix, Germ.prodLift_x, Matrix.of_apply, Function.comp_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, N]
    rw [← maps_to_val_eq _ (hm k b).1]
    exact (hm k b).2.symm
  intro h₀
  rw [h₁, ← RingHom.map_det] at h₀
  have hN : N.det = 0 := by simpa using h₀
  apply det_bound_divisibility
  rw [h₂, ← RingHom.map_det, hN, map_zero]

theorem lifted_matrix_det_nonzero (hr_applied : germ_closure_properties_height_bound_roth_theorem_2) (hR : 𝒢.valuation_compatibility_state_machine_expansion a X L 2) (boolean_component_weight : 𝒢.independent_pair_structure X L v) (hf : 𝒢.galois_divisor_group a X L f)
    (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) (det_bound_divisibility : (scaled_submatrix (𝒢.z.val ∘ f) (𝒢.prodLift_x v f) I).det ≠ 0) :
    (Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b))).det ≠ 0 := by
  rw [lifted_matrix_equals_mapMatrix ε f I v v' hlift, ← RingHom.map_det]
  exact (map_ne_zero ε.j).2 (original_matrix_det_nonzero f I v hr_applied hR boolean_component_weight hf det_bound_divisibility)

omit [Fintype ι] in
private theorem evaluation_as_matrix_vector_product (g : Fin r → 𝒢'.K) (k : Fin r) :
    log_deriv_pairing (ε.j ∘ f ∘ I) g (v' (.inl k)) =
      ((Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b))) *ᵥ g) k := by
  simp only [log_deriv_pairing, Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem evaluation_in_ring_and_valued (hr_applied : germ_closure_properties_height_bound_roth_theorem_2) (hR : 𝒢.valuation_compatibility_state_machine_expansion a X L 2) (boolean_component_weight : 𝒢.independent_pair_structure X L v) (hf : 𝒢.galois_divisor_group a X L f)
    (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) (g : Fin r → 𝒢'.K) (hg : ∀ b, g b ∈ 𝒢'.z.A) (a : Fin r) :
    log_deriv_pairing (ε.j ∘ f ∘ I) g (v' (.inl a)) ∈ 𝒢'.z.A ∧
      𝒢'.z.val (log_deriv_pairing (ε.j ∘ f ∘ I) g (v' (.inl a))) =
        (scaled_submatrix (𝒢.z.val ∘ f) (𝒢.prodLift_x v f) I *ᵥ (𝒢'.z.val ∘ g)) a := by
  have hm := fun b => valuation_of_ratio_in_valuation_ring f v hr_applied hR boolean_component_weight hf a (I b)
  have heq : log_deriv_pairing (ε.j ∘ f ∘ I) g (v' (.inl a)) = ∑ b, g b * ε.j (v a (f (I b)) / f (I b)) := by
    simp only [log_deriv_pairing, Function.comp_apply, hlift, map_div₀]
  have hmem : ∀ b ∈ Finset.univ, g b * ε.j (v a (f (I b)) / f (I b)) ∈ 𝒢'.z.A :=
    fun b _ => mul_mem (hg b) (embedding_preserves_valuation ε (hm b).1).1
  rw [heq]
  refine ⟨𝒢'.z.A.sum_mem hmem, ?_⟩
  rw [valuation_preserves_finite_sum _ _ _ hmem]
  simp only [Matrix.mulVec, dotProduct, scaled_submatrix, Germ.prodLift_x, Matrix.of_apply, Function.comp_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations _ (hg b) (embedding_preserves_valuation ε (hm b).1).1, (embedding_preserves_valuation ε (hm b).1).2, (hm b).2, mul_comm]

theorem span_surjectivity_valuation_derivation_germ_bounds (hr_applied : germ_closure_properties_height_bound_roth_theorem_2) (hR : 𝒢.valuation_compatibility_state_machine_expansion a X L 2) (boolean_component_weight : 𝒢.independent_pair_structure X L v)
    (hf : 𝒢.galois_divisor_group a X L f) (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y))
    (det_bound_divisibility : (scaled_submatrix (𝒢.z.val ∘ f) (𝒢.prodLift_x v f) I).det ≠ 0) (y : Fin r → 𝒢'.K) :
    ∃ d ∈ Submodule.span 𝒢'.K (Set.range v'), ∀ i, d (ε.j (f (I i))) / ε.j (f (I i)) = y i := by
  set M := Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b)) with hM
  have det_diag_product : IsUnit M.det := isUnit_iff_ne_zero.2 (lifted_matrix_det_nonzero ε f I v v' hr_applied hR boolean_component_weight hf hlift det_bound_divisibility)
  set c := y ᵥ* M⁻¹
  refine ⟨∑ k, c k • v' (.inl k),
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), fun i => ?_⟩
  have hc : c ᵥ* M = y := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul M det_diag_product, Matrix.vecMul_one]
  rw [← hc, sum_derivations_eval, Finset.sum_div]
  simp only [Matrix.vecMul, dotProduct, hM, Matrix.of_apply, mul_div_assoc]

theorem evaluation_injective_valuation_derivation_germ_bounds (hr_applied : germ_closure_properties_height_bound_roth_theorem_2) (hR : 𝒢.valuation_compatibility_state_machine_expansion a X L 2) (boolean_component_weight : 𝒢.independent_pair_structure X L v)
    (hf : 𝒢.galois_divisor_group a X L f) (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y))
    (det_bound_divisibility : (scaled_submatrix (𝒢.z.val ∘ f) (𝒢.prodLift_x v f) I).det ≠ 0) (γ g : Fin r → 𝒢'.K)
    (h : ∀ a, log_deriv_pairing (ε.j ∘ f ∘ I) γ (v' (.inl a)) = log_deriv_pairing (ε.j ∘ f ∘ I) g (v' (.inl a))) : γ = g := by
  set M := Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b)) with hM
  have det_diag_product : IsUnit M.det := isUnit_iff_ne_zero.2 (lifted_matrix_det_nonzero ε f I v v' hr_applied hR boolean_component_weight hf hlift det_bound_divisibility)
  have h_eval_property : M *ᵥ γ = M *ᵥ g := funext fun k => by
    rw [hM, ← evaluation_as_matrix_vector_product ε f I v', ← evaluation_as_matrix_vector_product ε f I v', h k]
  calc γ = M⁻¹ *ᵥ (M *ᵥ γ) := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M det_diag_product, Matrix.one_mulVec]
    _ = g := by rw [h_eval_property, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M det_diag_product, Matrix.one_mulVec]

theorem derivation_vanishing_implies_zero_valuation_derivation_germ_bounds (hr_applied : germ_closure_properties_height_bound_roth_theorem_2) (hR : 𝒢.valuation_compatibility_state_machine_expansion a X L 2) (boolean_component_weight : 𝒢.independent_pair_structure X L v)
    (hf : 𝒢.galois_divisor_group a X L f) (hlift : ∀ y i, v' (.inl i) (ε.j y) = ε.j (v i y)) (hnew : ∀ y i, v' (.inr i) (ε.j y) = 0)
    (det_bound_divisibility : (scaled_submatrix (𝒢.z.val ∘ f) (𝒢.prodLift_x v f) I).det ≠ 0) {τ : Type} (c : τ → 𝒢'.K)
    (hc : ∀ k ∉ Set.range ε.e, 𝒢'.T k ∈ Set.range c) (d : Derivation ℚ 𝒢'.K 𝒢'.K)
    (hd : d ∈ Submodule.span 𝒢'.K (Set.range v')) (bilinear_form_action_on_basis : ∀ i, d (ε.j (f (I i))) = 0) (hdc : ∀ i, d (c i) = 0) :
    d = 0 := by
  set M := Matrix.of fun a b => v' (.inl a) (ε.j (f (I b))) / ε.j (f (I b)) with hM
  have det_diag_product : IsUnit M.det := isUnit_iff_ne_zero.2 (lifted_matrix_det_nonzero ε f I v v' hr_applied hR boolean_component_weight hf hlift det_bound_divisibility)
  obtain ⟨coef, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hd
  have happ : ∀ x : 𝒢.K, (∑ k, coef k • v' k) (ε.j x) = ∑ k, coef (.inl k) * v' (.inl k) (ε.j x) := by
    intro x
    rw [sum_derivations_eval, Fintype.sum_sum_type]
    simp [hnew]
  have house_zero_eq_zero_house_function_and_theta_polynomials : (coef ∘ Sum.inl) ᵥ* M = 0 := funext fun i => by
    simp only [Matrix.vecMul, dotProduct, hM, Matrix.of_apply, Function.comp_apply, Pi.zero_apply, ← mul_div_assoc,
      ← Finset.sum_div]
    rw [← happ, bilinear_form_action_on_basis i, zero_div]
  have hinl : coef ∘ Sum.inl = 0 := by
    rw [← Matrix.vecMul_one (coef ∘ Sum.inl), ← Matrix.mul_nonsing_inv M det_diag_product, ← Matrix.vecMul_vecMul, house_zero_eq_zero_house_function_and_theta_polynomials,
      Matrix.zero_vecMul]
  have h_forall_b_y : ∀ x : 𝒢.K, (∑ k, coef k • v' k) (ε.j x) = 0 := by
    intro x
    rw [happ]
    exact Finset.sum_eq_zero fun k _ => by simp [show coef (.inl k) = 0 from congrFun hinl k]
  refine recurrence_cost_and_monotonicity.structure_constant_uniqueness hr_applied 𝒢' _ fun k => ?_
  by_cases hk : k ∈ Set.range ε.e
  · obtain ⟨i, rfl⟩ := hk
    rw [ε.coord]
    exact h_forall_b_y _
  · obtain ⟨t, ht⟩ := hc k hk
    rw [← ht]
    exact hdc t

section subalgebra_extension_existence
variable {K κ : Type} [Field K] [CharZero K] [Fintype κ] (t g : κ → K)

private theorem evaluation_additive_valuation_derivation_germ_bounds (x y : Derivation ℚ K K) : log_deriv_pairing t g (x + y) = log_deriv_pairing t g x + log_deriv_pairing t g y := by
  simp only [log_deriv_pairing, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]

private theorem evaluation_smul_valuation_derivation_germ_bounds (c : K) (x : Derivation ℚ K K) : log_deriv_pairing t g (c • x) = c * log_deriv_pairing t g x := by
  simp only [log_deriv_pairing, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem evaluation_zero_valuation_derivation_germ_bounds : log_deriv_pairing t g 0 = 0 := by
  simp [log_deriv_pairing]
end subalgebra_extension_existence

theorem evaluation_agrees_on_span {K κ κ' μ : Type} [Field K] [CharZero K] [Fintype κ] [Fintype κ'] (t g : κ → K)
    (t' g' : κ' → K) (e : μ → Derivation ℚ K K) (h : ∀ m, log_deriv_pairing t g (e m) = log_deriv_pairing t' g' (e m))
    {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K (Set.range e)) : log_deriv_pairing t g d = log_deriv_pairing t' g' d := by
  induction hd using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact h m
  | zero => rw [evaluation_zero_valuation_derivation_germ_bounds, evaluation_zero_valuation_derivation_germ_bounds]
  | add x y _ _ hx hy => rw [evaluation_additive_valuation_derivation_germ_bounds, evaluation_additive_valuation_derivation_germ_bounds, hx, hy]
  | smul c x _ hx => rw [evaluation_smul_valuation_derivation_germ_bounds, evaluation_smul_valuation_derivation_germ_bounds, hx]

theorem gamma_value_in_range_or_shifted {K ι κ : Type} [Field K] [Fintype κ] [DecidableEq κ] {R : ℕ} (hR : 0 < R)
    (f : ι → K) (γ : κ → K) (l : κ) (hl : γ l = 1) (h : bounded_ratio_condition_height_bound_roth_theorem R f γ) (i : κ) (hi : i ≠ l) :
    γ i ∈ Set.range f ∨ γ i + 1 ∈ Set.range f := by
  have h₁ := h l (fun j => if j = i then 1 else 0) fun j => by split_ifs <;> (simp; try omega)
  have h₂ := h l (fun j => (if j = i then 1 else 0) + if j = l then 1 else 0) fun j => by
    by_cases hji : j = i
    · subst hji
      simp [hi]
      omega
    · by_cases hjl : j = l <;> (simp [hji, hjl, Ne.symm hi]; try omega)
  simp only [hl, div_one, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Int.cast_add, add_mul, Finset.sum_add_distrib] at h₁ h₂
  rcases h₁ with h₁ | h₁
  · right
    rcases h₂ with h₂ | h₂
    · rw [h₁, zero_add] at h₂
      exact absurd h₂ one_ne_zero
    · exact h₂
  · exact Or.inl h₁

end bounded_height_framework.V.height_bound_roth_theorem.valuation_derivation_germ_bounds
