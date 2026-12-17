module
public import Proofs.patched_minor_determinant

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.char_zero_construction

open MvPolynomial descent_data_frobenius_lifting Matrix bounded_height_framework.graded_localization_algebra valuation_ring_division_transfer TensorProduct

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : geometric_data_bundle R K g}

private theorem integral_closure_base_change (B : Type) [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] {ι : Type} {y : ι → K} {x : K} (hx : x ∈ normalized_weyl_element R y) : x ∈ normalized_weyl_element B y := by
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact Algebra.subset_adjoin hz
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply R B K]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

private def almost_integral_element {ι : Type} (y : ι → K) (h : R) (x : K) : Prop :=
  ∃ N : ℕ, algebraMap R K h ^ N * x ∈ normalized_weyl_element R y ∧ (algebraMap R K h = 0 → N = 0)

private theorem almost_integral_element.add {ι : Type} {y : ι → K} {h : R} {x x' : K} (hx : almost_integral_element y h x)
    (hx' : almost_integral_element y h x') : almost_integral_element y h (x + x') := by
  obtain ⟨M, hM, omega1_relation⟩ := hx
  obtain ⟨N, hN, valuation_bound_submodule_2⟩ := hx'
  refine ⟨M + N, ?_, fun h0 => by rw [omega1_relation h0, valuation_bound_submodule_2 h0]⟩
  have e : algebraMap R K h ^ (M + N) * (x + x') = algebraMap R K h ^ N * (algebraMap R K h ^ M * x) +
      algebraMap R K h ^ M * (algebraMap R K h ^ N * x') := by ring
  rw [e]
  exact add_mem (mul_mem (pow_mem ((normalized_weyl_element R y).algebraMap_mem h) _) hM)
    (mul_mem (pow_mem ((normalized_weyl_element R y).algebraMap_mem h) _) hN)

private theorem almost_integral_element.mul {ι : Type} {y : ι → K} {h : R} {x x' : K} (hx : almost_integral_element y h x)
    (hx' : almost_integral_element y h x') : almost_integral_element y h (x * x') := by
  obtain ⟨M, hM, omega1_relation⟩ := hx
  obtain ⟨N, hN, valuation_bound_submodule_2⟩ := hx'
  refine ⟨M + N, ?_, fun h0 => by rw [omega1_relation h0, valuation_bound_submodule_2 h0]⟩
  have e : algebraMap R K h ^ (M + N) * (x * x') =
      (algebraMap R K h ^ M * x) * (algebraMap R K h ^ N * x') := by ring
  rw [e]
  exact mul_mem hM hN

private theorem almost_integral_element.of_mem_x {ι : Type} {y : ι → K} {h : R} {x : K} (hx : x ∈ normalized_weyl_element R y) :
    almost_integral_element y h x :=
  ⟨0, by rwa [pow_zero, one_mul], fun _ => rfl⟩

private theorem almost_integral_via_localization {ι : Type} (y : ι → K) (h : R) {x : K}
    (hx : x ∈ normalized_weyl_element (adjoin_inverse_eval K h) y) : almost_integral_element y h x := by
  have hbase : ∀ b ∈ adjoin_inverse_eval K h, almost_integral_element y h b := fun b hb => by
    induction hb using Algebra.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff] at hz
      subst hz
      by_cases h0 : algebraMap R K h = 0
      · exact almost_integral_element.of_mem_x (by rw [h0, _root_.inv_zero]; exact zero_mem _)
      · exact ⟨1, by rw [pow_one, _root_.mul_inv_cancel₀ h0]; exact one_mem _, fun h' => absurd h' h0⟩
    | algebraMap r => exact almost_integral_element.of_mem_x ((normalized_weyl_element R y).algebraMap_mem r)
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hb
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨p, rfl⟩ := hz
    exact almost_integral_element.of_mem_x (ratio_in_subalgebra R y p.1 p.2)
  | algebraMap b => exact hbase b b.2
  | add a b _ _ ha hb => exact ha.add hb
  | mul a b _ _ ha hb => exact ha.mul hb

private theorem derivation_decomposition_existence {B : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (π : framed_variety_data F B) (c : F.base_type_2) :
    ∃ (κ : Type) (_ : Fintype κ) (U V : κ → K), (∀ m, U m ∈ normalized_weyl_element B F.coord) ∧
      (∀ m, V m ∈ normalized_weyl_element R F.coord) ∧ ∀ j, F.grading_map c j = ∑ m, U m * F.deriv j (V m) := by
  have hgr := π.graded_localization.gradient F.origin c
  rw [π.field_eq] at hgr
  have hy : F.coord F.origin ≠ 0 := F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin
  suffices H : ∃ (κ : Type) (_ : Fintype κ) (U V : κ → K), (∀ m, U m ∈ normalized_weyl_element B F.coord) ∧
      (∀ m, V m ∈ normalized_weyl_element R F.coord) ∧ ∀ j, (F.coord F.origin ^ 4)⁻¹ * (F.coord F.origin ^ 4 • F.grading_map c) j =
        ∑ m, U m * F.deriv j (V m) by
    obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := H
    refine ⟨κ, inferInstance, U, V, hU, hV, fun j => ?_⟩
    rw [← hrep j, Pi.smul_apply, smul_eq_mul, _root_.inv_mul_cancel_left₀ (pow_ne_zero 4 hy)]
  generalize F.coord F.origin ^ 4 • F.grading_map c = v at hgr ⊢
  induction hgr using Submodule.span_induction with
  | mem v boolean_component_weight =>
    obtain ⟨w, hw, a, b, rfl⟩ := boolean_component_weight
    have hw' : w / F.coord F.origin ^ 2 ∈ normalized_weyl_element B F.coord := (graded_component_map_valuation_ring_division_transfer B F.coord F.origin 2 ⟨w, hw⟩).2
    refine ⟨Bool, inferInstance, fun t => if t then w / F.coord F.origin ^ 2 * (F.coord b / F.coord F.origin) else -(w / F.coord F.origin ^ 2 * (F.coord a / F.coord F.origin)),
      fun t => if t then F.coord a / F.coord F.origin else F.coord b / F.coord F.origin, fun t => ?_, fun t => ?_, fun j => ?_⟩
    · cases t
      · exact neg_mem (mul_mem hw' (ratio_in_subalgebra B _ a F.origin))
      · exact mul_mem hw' (ratio_in_subalgebra B _ b F.origin)
    · cases t
      · exact ratio_in_subalgebra R _ b F.origin
      · exact ratio_in_subalgebra R _ a F.origin
    have hq : ∀ a, F.deriv j (F.coord a) = F.coord a / F.coord F.origin * F.deriv j (F.coord F.origin) + F.coord F.origin * F.deriv j (F.coord a / F.coord F.origin) :=
      fun a => by
        have := (F.deriv j).leibniz (F.coord a / F.coord F.origin) (F.coord F.origin)
        rwa [div_mul_cancel₀ _ hy, smul_eq_mul, smul_eq_mul] at this
    simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Pi.smul_apply, smul_eq_mul,
      π.deriv_eq, hq a, hq b]
    field_simp
    ring
  | zero =>
    exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun m => m.elim, fun m => m.elim,
      fun j => by simp⟩
  | add v v' _ _ boolean_component_weight hv' =>
    obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := boolean_component_weight
    obtain ⟨κ', _, U', V', hU', hV', eventually_nhdd⟩ := hv'
    refine ⟨κ ⊕ κ', inferInstance, Sum.elim U U', Sum.elim V V', fun m => ?_, fun m => ?_,
      fun j => ?_⟩
    · cases m
      · exact hU _
      · exact hU' _
    · cases m
      · exact hV _
      · exact hV' _
    rw [Fintype.sum_sum_type, Pi.add_apply, mul_add, hrep j, eventually_nhdd j]
    rfl
  | smul r v _ boolean_component_weight =>
    obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := boolean_component_weight
    refine ⟨κ, inferInstance, fun m => algebraMap B K r * U m, V,
      fun m => mul_mem ((normalized_weyl_element B F.coord).algebraMap_mem r) (hU m), hV, fun j => ?_⟩
    rw [Pi.smul_apply, Algebra.smul_def, mul_left_comm, hrep j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring

private theorem derivation_decomposition_evaluation {B S : Type} [CommRing B] [Algebra R B] [Algebra B K]
    (π : framed_variety_data F B) (L : Fin g → normalized_weyl_element B F.coord → S) (ev : S → K)
    (hf : ∀ i v, algebraMap B K (π.action_2 i) * ev (L i v) = π.graded_localization.field π.base i v) {E : Type}
    (ι : E → F.base_type_2) (e : E) {κ : Type} [Fintype κ] (U : κ → K) (V : κ → normalized_weyl_element B F.coord)
    (hrep : ∀ j, F.grading_map (ι e) j = ∑ m, U m * F.deriv j (V m)) (a : Fin g) :
    algebraMap B K (patched_minor_value π ι e a) = ∑ m, U m * ev (L a (V m)) := by
  have hw : IsUnit (π.action_2 a) := by
    unfold framed_variety_data.action_2 first_entry_indicator
    split_ifs
    · exact isUnit_one
    · exact π.h_minor_is_unit
  refine mul_left_cancel₀ (hw.map (algebraMap B K)).ne_zero ?_
  rw [← map_mul, patched_minor_value, mul_left_comm, Ring.mul_inverse_cancel _ hw, mul_one, Finset.mul_sum]
  have hf' : ∀ f, π.graded_localization.field π.base a f =
      ∑ j, π.graded_localization.coefficient_def π.base a j * F.deriv j f := fun f => by
    rw [π.graded_localization.field_as_updated_determinant, ← π.graded_localization.cofactor_expansion_row_update]
    simp [π.deriv_eq]
  have e₁ : ∀ m, algebraMap B K (π.action_2 a) * (U m * ev (L a (V m))) =
      ∑ j, U m * (π.graded_localization.coefficient_def π.base a j * F.deriv j (V m)) := fun m => by
    rw [mul_left_comm, hf a (V m), hf', Finset.mul_sum]
  simp_rw [e₁]
  rw [Finset.sum_comm]
  have hc := π.graded_localization.cofactor_minor_expansion π.base a (ι e)
  rw [π.field_eq, π.as_determinant] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hrep j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

private theorem pole_formula {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T]
    [Algebra B T] {π : framed_variety_data F B} {𝒟 : base_changed_data_type F B T} (hs : π.canonical_base_change_spec 𝒟) (c : F.base_type) :
    𝒟.pole c = 𝒟.red ↑(ratio_is_unit B F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c)⁻¹ := by
  rw [hs.2.2.2.2.1 c, hs.2.1]
  rfl

variable {h h' : R} {T T' : Type} [CommRing T] [Algebra (adjoin_inverse_eval K h) T] [CommRing T']
  [Algebra (adjoin_inverse_eval K h') T']

private theorem red_part_compatibility {energy_sum_def target_ring : Type} [CommRing energy_sum_def] [Algebra T energy_sum_def] [CommRing target_ring]
    [Algebra T' target_ring] {n n' : ℕ}
    {𝒟 : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' F.base_type (adjoin_inverse_eval K h) (normalized_weyl_element (adjoin_inverse_eval K h) F.coord) T energy_sum_def}
    {h_base_changed_data : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' F.base_type (adjoin_inverse_eval K h') (normalized_weyl_element (adjoin_inverse_eval K h') F.coord) T' target_ring}
    (hb : 𝒟.base = algebraMap (adjoin_inverse_eval K h) T) (hb' : h_base_changed_data.base = algebraMap (adjoin_inverse_eval K h') T')
    (hp : ∀ c, 𝒟.pole c = 𝒟.red ↑(ratio_is_unit (adjoin_inverse_eval K h) F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c)⁻¹)
    (hp' : ∀ c, h_base_changed_data.pole c = h_base_changed_data.red ↑(ratio_is_unit (adjoin_inverse_eval K h') F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c)⁻¹)
    (ψ : 𝒟.morphism_of_descent_data h_base_changed_data)
    (hc : ∀ r, ψ.map_coeff_addHom (algebraMap (adjoin_inverse_eval K h) T (algebraMap R _ r)) =
      algebraMap (adjoin_inverse_eval K h') T' (algebraMap R _ r))
    {x : K} (hx : x ∈ normalized_weyl_element R F.coord) (h₁ : x ∈ normalized_weyl_element (adjoin_inverse_eval K h) F.coord)
    (h₂ : x ∈ normalized_weyl_element (adjoin_inverse_eval K h') F.coord) : ψ.onFun (𝒟.red ⟨x, h₁⟩) = h_base_changed_data.red ⟨x, h₂⟩ := by
  have hinv : ∀ c, ψ.onFun (𝒟.red ↑(ratio_is_unit (adjoin_inverse_eval K h) F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c)⁻¹) =
      h_base_changed_data.red ↑(ratio_is_unit (adjoin_inverse_eval K h') F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c)⁻¹ := fun c => by
    rw [← hp, ← hp', ψ.pole_map_eq]
  have hdir : ∀ c, ψ.onFun (𝒟.red ↑(ratio_is_unit (adjoin_inverse_eval K h) F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c)) =
      h_base_changed_data.red ↑(ratio_is_unit (adjoin_inverse_eval K h') F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c) := fun c => by
    refine left_inv_eq_right_inv (a := h_base_changed_data.red ↑(ratio_is_unit (adjoin_inverse_eval K h') F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c)⁻¹)
      ?_ ?_
    · rw [← hinv c, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    · rw [← map_mul, Units.inv_mul, map_one]
  revert h₁ h₂
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨a, c⟩, rfl⟩ := hz
    intro h₁ h₂
    have e₁ : (⟨_, h₁⟩ : normalized_weyl_element (adjoin_inverse_eval K h) F.coord) =
        ↑(ratio_is_unit (adjoin_inverse_eval K h) F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin a) *
          ↑(ratio_is_unit (adjoin_inverse_eval K h) F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c)⁻¹ :=
      Subtype.ext (div_mul_div_cancel₀ (F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin)).symm
    have e₂ : (⟨_, h₂⟩ : normalized_weyl_element (adjoin_inverse_eval K h') F.coord) =
        ↑(ratio_is_unit (adjoin_inverse_eval K h') F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin a) *
          ↑(ratio_is_unit (adjoin_inverse_eval K h') F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c)⁻¹ :=
      Subtype.ext (div_mul_div_cancel₀ (F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin)).symm
    rw [e₁, e₂, map_mul, map_mul, map_mul, hdir a, hinv c]
  | algebraMap r =>
    intro h₁ h₂
    have e₁ : (⟨algebraMap R K r, h₁⟩ : normalized_weyl_element (adjoin_inverse_eval K h) F.coord) =
        algebraMap (adjoin_inverse_eval K h) _ (algebraMap R _ r) := Subtype.ext rfl
    have e₂ : (⟨algebraMap R K r, h₂⟩ : normalized_weyl_element (adjoin_inverse_eval K h') F.coord) =
        algebraMap (adjoin_inverse_eval K h') _ (algebraMap R _ r) := Subtype.ext rfl
    rw [e₁, e₂, 𝒟.residue_map_coe_eq_residue, h_base_changed_data.residue_map_coe_eq_residue, ψ.map_alg_hom_2, hb, hb', hc]
  | add x x' hx hx' ihx h_add_case =>
    intro h₁ h₂
    have e₁ : (⟨x + x', h₁⟩ : normalized_weyl_element (adjoin_inverse_eval K h) F.coord) =
        ⟨x, integral_closure_base_change (adjoin_inverse_eval K h) hx⟩ + ⟨x', integral_closure_base_change (adjoin_inverse_eval K h) hx'⟩ := rfl
    have e₂ : (⟨x + x', h₂⟩ : normalized_weyl_element (adjoin_inverse_eval K h') F.coord) =
        ⟨x, integral_closure_base_change (adjoin_inverse_eval K h') hx⟩ + ⟨x', integral_closure_base_change (adjoin_inverse_eval K h') hx'⟩ := rfl
    simp only [e₁, e₂, RingHom.map_add, ihx (integral_closure_base_change (adjoin_inverse_eval K h) hx) (integral_closure_base_change (adjoin_inverse_eval K h') hx), h_add_case (integral_closure_base_change (adjoin_inverse_eval K h) hx') (integral_closure_base_change (adjoin_inverse_eval K h') hx')]
  | mul x x' hx hx' ihx h_add_case =>
    intro h₁ h₂
    have e₁ : (⟨x * x', h₁⟩ : normalized_weyl_element (adjoin_inverse_eval K h) F.coord) =
        ⟨x, integral_closure_base_change (adjoin_inverse_eval K h) hx⟩ * ⟨x', integral_closure_base_change (adjoin_inverse_eval K h) hx'⟩ := rfl
    have e₂ : (⟨x * x', h₂⟩ : normalized_weyl_element (adjoin_inverse_eval K h') F.coord) =
        ⟨x, integral_closure_base_change (adjoin_inverse_eval K h') hx⟩ * ⟨x', integral_closure_base_change (adjoin_inverse_eval K h') hx'⟩ := rfl
    simp only [e₁, e₂, RingHom.map_mul, ihx (integral_closure_base_change (adjoin_inverse_eval K h) hx) (integral_closure_base_change (adjoin_inverse_eval K h') hx), h_add_case (integral_closure_base_change (adjoin_inverse_eval K h) hx') (integral_closure_base_change (adjoin_inverse_eval K h') hx')]

private theorem matrix_action_compatibility_patch_matrix_derivations {energy_sum_def target_ring : Type} [CommRing energy_sum_def] [Algebra T energy_sum_def] [CommRing target_ring]
    [Algebra T' target_ring] {n n' : ℕ} {π : framed_variety_data F (adjoin_inverse_eval K h)} {π' : framed_variety_data F (adjoin_inverse_eval K h')}
    {𝒟 : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' F.base_type (adjoin_inverse_eval K h) (normalized_weyl_element (adjoin_inverse_eval K h) F.coord) T energy_sum_def}
    {h_base_changed_data : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' F.base_type (adjoin_inverse_eval K h') (normalized_weyl_element (adjoin_inverse_eval K h') F.coord) T' target_ring}
    (hb : 𝒟.base = algebraMap (adjoin_inverse_eval K h) T) (hb' : h_base_changed_data.base = algebraMap (adjoin_inverse_eval K h') T')
    (hp : ∀ c, 𝒟.pole c = 𝒟.red ↑(ratio_is_unit (adjoin_inverse_eval K h) F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c)⁻¹)
    (hp' : ∀ c, h_base_changed_data.pole c = h_base_changed_data.red ↑(ratio_is_unit (adjoin_inverse_eval K h') F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin c)⁻¹)
    (hf : ∀ i v, algebraMap (adjoin_inverse_eval K h) K (π.action_2 i) * (𝒟.derivation_family i v : K) =
      π.graded_localization.field π.base i v)
    (hf' : ∀ i v, algebraMap (adjoin_inverse_eval K h') K (π'.action_2 i) * (h_base_changed_data.derivation_family i v : K) =
      π'.graded_localization.field π'.base i v) (ψ : 𝒟.morphism_of_descent_data h_base_changed_data)
    (hc : ∀ r, ψ.map_coeff_addHom (algebraMap (adjoin_inverse_eval K h) T (algebraMap R _ r)) =
      algebraMap (adjoin_inverse_eval K h') T' (algebraMap R _ r))
    {E : Type} (ι : E → F.base_type_2) (e : E) :
    ψ.matrix *ᵥ (fun i => ψ.map_coeff_addHom (algebraMap (adjoin_inverse_eval K h) T (patched_minor_value π ι e i))) =
      fun i => algebraMap (adjoin_inverse_eval K h') T' (patched_minor_value π' ι e i) := by
  classical
  obtain ⟨κ, _, U, V, hU, hV, hrep⟩ := derivation_decomposition_existence π (ι e)
  choose N hN valuation_bound_submodule_2 using fun m => almost_integral_via_localization F.coord h (hU m)
  set H := algebraMap R K h with hH
  set M := ∑ m, N m with hM
  have h_sigma_11 : H ∈ normalized_weyl_element R F.coord := (normalized_weyl_element R F.coord).algebraMap_mem h
  have conjunction_of_hyp : ∀ m, H ^ M * U m ∈ normalized_weyl_element R F.coord := fun m => by
    have hle : N m ≤ M := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact mul_mem (pow_mem h_sigma_11 _) (hN m)
  have omega1_relation : H = 0 → M = 0 := fun h0 => Finset.sum_eq_zero fun m _ => valuation_bound_submodule_2 m h0
  let V₁ : κ → normalized_weyl_element (adjoin_inverse_eval K h) F.coord := fun m => ⟨V m, integral_closure_base_change _ (hV m)⟩
  let V₂ : κ → normalized_weyl_element (adjoin_inverse_eval K h') F.coord := fun m => ⟨V m, integral_closure_base_change _ (hV m)⟩
  have hc₁ := derivation_decomposition_evaluation π _ _ hf ι e U V₁ hrep
  have hc₂ := derivation_decomposition_evaluation π' _ _ hf' ι e U V₂ hrep
  let χ : normalized_weyl_element (adjoin_inverse_eval K h) F.coord →+* _ := ψ.onFun.comp 𝒟.red
  let u : normalized_weyl_element (adjoin_inverse_eval K h) F.coord := ⟨H ^ M, integral_closure_base_change _ (pow_mem h_sigma_11 _)⟩
  have hu : IsUnit (χ u) := by
    refine IsUnit.map _ ?_
    by_cases h0 : H = 0
    · have e : u = 1 := Subtype.ext (by simp [u, omega1_relation h0])
      rw [e]
      exact isUnit_one
    · have hinv : H⁻¹ ∈ normalized_weyl_element (adjoin_inverse_eval K h) F.coord :=
        (normalized_weyl_element (adjoin_inverse_eval K h) F.coord).algebraMap_mem ⟨H⁻¹, Algebra.subset_adjoin rfl⟩
      have e : u = (⟨H, integral_closure_base_change _ h_sigma_11⟩ : normalized_weyl_element (adjoin_inverse_eval K h) F.coord) ^ M :=
        Subtype.ext (by simp [u])
      rw [e]
      exact IsUnit.pow M ⟨Units.mkOfMulEqOne _ ⟨H⁻¹, hinv⟩ (Subtype.ext (_root_.mul_inv_cancel₀ h0)), rfl⟩
  have hs₁ : ∀ a, algebraMap (adjoin_inverse_eval K h) (normalized_weyl_element (adjoin_inverse_eval K h) F.coord) (patched_minor_value π ι e a) =
      ∑ m, ⟨U m, hU m⟩ * 𝒟.derivation_family a (V₁ m) := fun a => Subtype.ext (by simpa using hc₁ a)
  have hV₂ : ∀ m, h_base_changed_data.red (V₂ m) = ψ.onFun (𝒟.red (V₁ m)) := fun m =>
    (red_part_compatibility hb hb' hp hp' ψ hc (hV m) (V₁ m).2 (V₂ m).2).symm
  funext b
  apply h_base_changed_data.injective
  refine hu.mul_left_cancel ?_
  have hL : algebraMap T' _ ((ψ.matrix *ᵥ fun i => ψ.map_coeff_addHom (algebraMap (adjoin_inverse_eval K h) T
      (patched_minor_value π ι e i))) b) = ∑ m, χ ⟨U m, hU m⟩ * h_base_changed_data.red (h_base_changed_data.derivation_family b (V₂ m)) := by
    have e₁ : ∀ a, algebraMap T' _ (ψ.map_coeff_addHom (algebraMap (adjoin_inverse_eval K h) T (patched_minor_value π ι e a))) =
        ∑ m, χ ⟨U m, hU m⟩ * ψ.onFun (𝒟.field a (𝒟.red (V₁ m))) := fun a => by
      rw [← ψ.map_alg_hom_2, ← hb, ← 𝒟.residue_map_coe_eq_residue, hs₁ a, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, map_mul, 𝒟.field_red_commutes]
      rfl
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, e₁, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have k₁ := (h_base_changed_data.field_red_commutes b (V₂ m)).symm.trans ((congrArg (h_base_changed_data.field b) (hV₂ m)).trans
      (ψ.field_action_eq b _))
    simp only [Algebra.smul_def] at k₁
    refine Eq.trans ?_ (congrArg (χ ⟨U m, hU m⟩ * ·) k₁).symm
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have h_chi_2 : χ u = h_base_changed_data.red ⟨H ^ M, integral_closure_base_change _ (pow_mem h_sigma_11 _)⟩ :=
    red_part_compatibility hb hb' hp hp' ψ hc (pow_mem h_sigma_11 _) _ _
  have h_chi_mul : ∀ m, χ u * χ ⟨U m, hU m⟩ =
      h_base_changed_data.red ⟨H ^ M * U m, integral_closure_base_change _ (conjunction_of_hyp m)⟩ := fun m =>
    (map_mul χ u ⟨U m, hU m⟩).symm.trans (red_part_compatibility hb hb' hp hp' ψ hc (conjunction_of_hyp m) _ _)
  have h_algebra_map_eq_2 : χ u * algebraMap T' _ (algebraMap (adjoin_inverse_eval K h') T' (patched_minor_value π' ι e b)) =
      h_base_changed_data.red (⟨H ^ M, integral_closure_base_change _ (pow_mem h_sigma_11 _)⟩ *
        algebraMap (adjoin_inverse_eval K h') (normalized_weyl_element (adjoin_inverse_eval K h') F.coord) (patched_minor_value π' ι e b)) := by
    simp only [RingHom.map_mul, h_base_changed_data.residue_map_coe_eq_residue, hb', h_chi_2]
  refine (congrArg (χ u * ·) hL).trans (Eq.trans ?_ h_algebra_map_eq_2.symm)
  simp only [Finset.mul_sum, ← mul_assoc, h_chi_mul, ← RingHom.map_mul, ← map_sum]
  refine congrArg _ (Subtype.ext ?_)
  have := hc₂ b
  simp only [AddSubmonoidClass.coe_finset_sum, Subalgebra.coe_mul] at this ⊢
  rw [show ((algebraMap (adjoin_inverse_eval K h') (normalized_weyl_element (adjoin_inverse_eval K h') F.coord) (patched_minor_value π' ι e b) :
    normalized_weyl_element (adjoin_inverse_eval K h') F.coord) : K) = algebraMap (adjoin_inverse_eval K h') K (patched_minor_value π' ι e b) from rfl, this,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

public theorem patch_matrix_compatibility_public : patch_matrix_compatibility := by
  intro R K E _ _ _ g F ι k _ ρ h h' T T' _ _ _ _ _ _ _ _ P P' φ e
  letI := P.algebra
  letI := P'.algebra
  have hc : ∀ r, φ.map_coeff_addHom (algebraMap (adjoin_inverse_eval K h) T (algebraMap R _ r)) =
      algebraMap (adjoin_inverse_eval K h') T' (algebraMap R _ r) := fun r => by
    rw [P.algebraMap_eq, P'.algebraMap_eq]
    exact φ.coord_map (ρ.red r)
  have e₁ := P.standard.1
  have e₂ := P'.standard.1
  change φ.matrix *ᵥ (fun i => φ.map_coeff_addHom (P.polynomial_dual_number_geometry.base (patched_minor_value P.patch ι e i))) =
    fun i => P'.polynomial_dual_number_geometry.base (patched_minor_value P'.patch ι e i)
  rw [e₁, e₂]
  exact matrix_action_compatibility_patch_matrix_derivations P.standard.1 P'.standard.1 (pole_formula P.standard) (pole_formula P'.standard)
    P.standard.2.2.2.2.2.2 P'.standard.2.2.2.2.2.2 φ.tomorphism_of_descent_data hc ι e

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.char_zero_construction
