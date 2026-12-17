module
public import Proofs.integral_lift_descent_bounds
public import Proofs.dual_basis_filtration_transfer
public import Proofs.partial_derivative_ramification
public import Proofs.mv_poly_derivation

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.heights_valuations_kahler

open NumberField Module Polynomial IntermediateField bounded_height_framework.V Finset

namespace kernel_element_valuation_bound

section section_name_11

variable {R F : Type} [Field R] [Field F] (z : valuation_data_diophantine_approximation_framework_2 R F)

private theorem val_agrees_with_phi_valuation_filtration_derivatives {a : R} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [valuation_data_diophantine_approximation_framework_2.val, h]

private theorem add_preserves_val {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z ha, val_agrees_with_phi_valuation_filtration_derivatives z hb, val_agrees_with_phi_valuation_filtration_derivatives z (z.A.add_mem ha hb), ← map_add]
  rfl

private theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z ha, val_agrees_with_phi_valuation_filtration_derivatives z hb, val_agrees_with_phi_valuation_filtration_derivatives z (z.A.mul_mem ha hb), ← map_mul]
  rfl

private theorem val_neg_on_sub {a : R} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z ha, val_agrees_with_phi_valuation_filtration_derivatives z (z.A.neg_mem ha), ← map_neg]
  rfl

private theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations : z.val 0 = 0 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z z.A.zero_mem, ← map_zero z.φ]
  rfl

private theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations : z.val 1 = 1 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z z.A.one_mem, ← map_one z.φ]
  rfl

private theorem val_sum_on_A {ι : Type} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ z.A) :
    ∑ i ∈ s, f i ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨z.A.zero_mem, by simpa using valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations z⟩
  | insert i s hi ih =>
    have h' := ih fun j hj => h j (mem_insert_of_mem hj)
    have hi' := h i (mem_insert_self i s)
    rw [sum_insert hi, sum_insert hi]
    exact ⟨z.A.add_mem hi' h'.1, by rw [add_preserves_val z hi' h'.1, h'.2]⟩

end section_name_11

section Pullback

variable {F R M : Type} [Field F] [CharZero F] [Field R] [CharZero R] [Algebra F R]

private def restrict_filtered_structure_along_ring_map (z : valuation_data_diophantine_approximation_framework_2 R F) (hc : ∀ c : F, algebraMap F R c ∈ z.A ∧ z.val (algebraMap F R c) = c)
    {L : ℕ} (S : subadditive_monotone_functional F M L) : subadditive_monotone_functional R M L where
  V α ρ l := {a | a ∈ z.A ∧ z.val a ∈ S.V α ρ l}
  mono α ρ ρ' l l' hρ hl a ha := ⟨ha.1, S.mono α ρ ρ' l l' hρ hl ha.2⟩
  zero_mem α ρ l := ⟨z.A.zero_mem, by rw [valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]; exact S.zero_mem α ρ l⟩
  one_mem := ⟨z.A.one_mem, by rw [valuation_maps_one_to_one_valuation_ring_hom_and_derivations]; exact S.one_mem⟩
  neg_mem α ρ l a ha := ⟨z.A.neg_mem ha.1, by rw [val_neg_on_sub z ha.1]; exact S.neg_mem α ρ l _ ha.2⟩
  add_mem α ρ l a b ha hb :=
    ⟨z.A.add_mem ha.1 hb.1, by rw [add_preserves_val z ha.1 hb.1]; exact S.add_mem α ρ l _ _ ha.2 hb.2⟩
  mul_mem α β ρ ρ' l l' a b ha hb :=
    ⟨z.A.mul_mem ha.1 hb.1, by rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z ha.1 hb.1]; exact S.mul_mem α β ρ ρ' l l' _ _ ha.2 hb.2⟩
  inv_mem j hj := by
    have h := hc ((j : ℚ)⁻¹ : F)
    have e : algebraMap ℚ R (j : ℚ)⁻¹ = algebraMap F R ((j : ℚ)⁻¹ : F) := by simp
    refine ⟨e ▸ h.1, ?_⟩
    rw [e, h.2]
    simpa using S.inv_mem j hj

end Pullback

section auxiliary_system_monotonicity

private theorem iterate_derivation_sum {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (δ : Derivation R A A)
    (n : ℕ) {ι : Type} (s : Finset ι) (f : ι → A) : δ^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, δ^[n] (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

private theorem iterated_derivation_mul_constant_valuation_ring_hom_and_derivations {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) {c : A} (hc : δ c = 0) (n : ℕ) (u : A) : δ^[n] (u * c) = δ^[n] u * c := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Derivation.leibniz, hc, smul_zero, zero_add,
      smul_eq_mul, mul_comm c, ih]

private theorem factorial_inv_in_filtration {R M : Type} [Field R] [CharZero R] {L : ℕ} (S : subadditive_monotone_functional R M L) {j : ℕ}
    (hj : j ≤ L) : (j.factorial : R)⁻¹ ∈ S.V 0 0 j := by
  induction j with
  | zero => simpa using S.one_mem
  | succ j ih =>
    have h1 := S.inv_mem (j + 1) hj
    have h := S.mul_mem _ _ _ _ _ _ _ _ (ih (by omega)) h1
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]
    simpa using h

variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : witt_polynomial_data F K} {M : Type} [DecidableEq M]
  (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M))

private theorem partial_derivative_vanishes_on_range_inl (l : M) {u : P.L} (hu : u ∈ P.sub_2 (Set.range Sum.inl)) :
    P.pd (.inr l) u = 0 := by
  induction hu using IntermediateField.adjoin_induction with
  | mem u hu =>
    simp only [Set.mem_iUnion, Set.mem_range] at hu
    obtain ⟨_, ⟨j, rfl⟩, f, rfl⟩ := hu
    rw [P.pd_diagonal]
    simp
  | algebraMap c => exact Derivation.map_algebraMap _ _
  | add u v _ _ hu boolean_component_weight => rw [map_add, hu, boolean_component_weight, add_zero]
  | inv u _ h => rw [Derivation.leibniz_inv, h, smul_zero]
  | mul u v _ _ h₁ h₂ => rw [Derivation.leibniz, h₁, h₂, smul_zero, smul_zero, add_zero]

private theorem pd_iterate_on_x (i : M) (f : K) (r : ℕ) :
    (P.pd (.inr i))^[r] (P.x (.inr i) f) = P.x (.inr i) ((⇑𝓑.D)^[r] f) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ih, P.pd_diagonal, ↓reduceIte]

private theorem coefficient_extraction_via_matrix_inverse (a j : 𝓑.witt_polynomial_data_index_type) :
    derived_automorphism P a (P.x (.inl j) 𝓑.t) = (Matrix.of fun j b => one_point_coords P (.inl j) b)⁻¹ a j := by
  simp only [derived_automorphism, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul, P.pd_diagonal,
    Sum.inl.injEq, 𝓑.det_t_eq_one, map_one]
  simp

private theorem iterated_partial_derivative_expansion (l : M) (j : 𝓑.witt_polynomial_data_index_type) (n : ℕ) :
    (P.pd (.inr l))^[n] (transition_coefficient_heights_valuations_kahler P l j) = ∑ a, P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a)) *
      (Matrix.of fun j b => one_point_coords P (.inl j) b)⁻¹ a j := by
  rw [transition_coefficient_heights_valuations_kahler, iterate_derivation_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [coefficient_extraction_via_matrix_inverse, iterated_derivation_mul_constant_valuation_ring_hom_and_derivations _ (partial_derivative_vanishes_on_range_inl P l (coefficientwise_derivations.matrix_inverse_entry_in P a j)), one_point_coords,
    pd_iterate_on_x]

end auxiliary_system_monotonicity

section Values

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : witt_polynomial_data F K} {y : K} {H : ℝ}
  {q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K} {M : Type} [DecidableEq M] {x : M → upper_range_set F K} {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)}
  {z : valuation_data_diophantine_approximation_framework_2 P.L F}

private theorem basis_element_in_first_component (hPl : ∀ j, witt_vector_construction 𝓑 y H (q j)) (j : 𝓑.witt_polynomial_data_index_type) (b : 𝓑.witt_polynomial_data_index_type) : 𝓑.s b ∈ (q j).1 := by
  have ht := ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
  have hd := ((hPl j).2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  exact mul_mem (pow_mem ht _) hd

private theorem approx_relation_matrix_inverse (hPl : ∀ j, witt_vector_construction 𝓑 y H (q j)) (hN : separating_valuations_heights_valuations_kahler 𝓑 q) (hz : derivation_valuation_ring P z (Sum.elim q x))
    (a j : 𝓑.witt_polynomial_data_index_type) : (Matrix.of fun j b => one_point_coords P (.inl j) b)⁻¹ a j ∈ z.A ∧
      z.val ((Matrix.of fun j b => one_point_coords P (.inl j) b)⁻¹ a j) = inverse_basis_transition_matrix 𝓑 q a j := by
  have hm : ∀ j b, one_point_coords P (.inl j) b ∈ z.A := fun j b => (hz.mem (.inl j) _ (basis_element_in_first_component hPl j b)).1
  let N : Matrix 𝓑.witt_polynomial_data_index_type 𝓑.witt_polynomial_data_index_type z.A := Matrix.of fun j b => ⟨one_point_coords P (.inl j) b, hm j b⟩
  have hN' : (Matrix.of fun j b => one_point_coords P (.inl j) b) = z.A.subtype.mapMatrix N := by
    ext
    rfl
  have hV : z.φ.mapMatrix N = Matrix.of fun j b => valuation_apply_x (q j) (𝓑.s b) := by
    ext j b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    show z.φ ⟨one_point_coords P (.inl j) b, hm j b⟩ = _
    rw [← val_agrees_with_phi_valuation_filtration_derivatives z (hm j b)]
    exact (hz.mem (.inl j) _ (basis_element_in_first_component hPl j b)).2
  have h_forall_k_j : z.φ N.det = (Matrix.of fun j b => valuation_apply_x (q j) (𝓑.s b)).det := by
    rw [RingHom.map_det, hV]
  have h_val_nonneg : (N.det : P.L) ∈ z.A := N.det.2
  have moller_character_formula : z.val (N.det : P.L) ≠ 0 := by
    rw [val_agrees_with_phi_valuation_filtration_derivatives z h_val_nonneg]
    exact h_forall_k_j ▸ hN.2.2
  have kernel_nonzero : (N.det : P.L) ≠ 0 := fun h => moller_character_formula (by rw [h, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations])
  have h_inv_f_in_a : (N.det : P.L)⁻¹ ∈ z.A := hz.inv _ h_val_nonneg moller_character_formula
  have inv_mul_ne_zero : z.val ((N.det : P.L)⁻¹) = (z.φ N.det)⁻¹ := by
    have h1 : z.val ((N.det : P.L)⁻¹ * N.det) = 1 := by rw [inv_mul_cancel₀ kernel_nonzero]; exact valuation_maps_one_to_one_valuation_ring_hom_and_derivations z
    rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z h_inv_f_in_a h_val_nonneg, val_agrees_with_phi_valuation_filtration_derivatives z h_val_nonneg] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hentry : (Matrix.of fun j b => one_point_coords P (.inl j) b)⁻¹ a j = (N.det : P.L)⁻¹ * (N.adjugate a j : P.L) := by
    rw [hN', Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate, Matrix.smul_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rfl
  have adjugate_valuation_bound : (N.adjugate a j : P.L) ∈ z.A := (N.adjugate a j).2
  rw [hentry]
  refine ⟨z.A.mul_mem h_inv_f_in_a adjugate_valuation_bound, ?_⟩
  rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z h_inv_f_in_a adjugate_valuation_bound, inv_mul_ne_zero, val_agrees_with_phi_valuation_filtration_derivatives z adjugate_valuation_bound, inverse_basis_transition_matrix, Matrix.inv_def, ← hV,
    ← RingHom.map_adjugate, ← RingHom.map_det, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    smul_eq_mul, Ring.inverse_eq_inv']

end Values

private theorem valuation_set_monotone_valuation_set_properties {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} (S : subadditive_monotone_functional R M L) {a : R}
    {α α' : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ} (h : a ∈ S.V α ρ l) (hα : α = α') (hρ : ρ ≤ ρ') (hl : l ≤ l') :
    a ∈ S.V α' ρ' l' :=
  hα ▸ S.mono α ρ ρ' l l' hρ hl h

private theorem valuation_additive_linearity {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (auxiliary_inequality_main_result : ultrafilter_limit_field_axioms)
    (O : upper_range_set F K) {ι : Type} (s : Finset ι) (f : ι → K) (c : ι → F) (hf : ∀ i, f i ∈ O.1) :
    valuation_apply_x O (∑ i ∈ s, f i * algebraMap F K (c i)) = ∑ i ∈ s, valuation_apply_x O (f i) * c i := by
  obtain ⟨φ, hφ, hc, -⟩ := (auxiliary_inequality_main_result F K).1 O
  have hmem : ∑ i ∈ s, f i * algebraMap F K (c i) ∈ O.1 := sum_mem fun i _ => mul_mem (hf i) (O.2.1 _)
  have e : (⟨_, hmem⟩ : O.1) = ∑ i ∈ s, (⟨f i, hf i⟩ : O.1) * ⟨algebraMap F K (c i), O.2.1 _⟩ := by
    ext
    simp
  rw [← hφ ⟨_, hmem⟩, e, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, hφ, hφ, hc]

end kernel_element_valuation_bound

open kernel_element_valuation_bound in
theorem module_inst_heights_valuations_kahler : kernel_element_valuation_bound := by
  intro auxiliary_inequality_main_result global_height F K _ _ _ _ 𝓑 y H q Γ M _ _ x L S P z Y e Φ hPl hN hΓ hx hz hT he hΦ l n a b scaled_bound_lower
  classical
  let S' := restrict_filtered_structure_along_ring_map z hz.const S
  change Φ.matrix_of_element (Y.derivative_element l n) a b ∈ S'.V _ _ _
  have tower_growth_result : ∀ {f : K}, f ∈ Γ → ∀ r : ℕ, (⇑𝓑.D)^[r] f ∈ (x l).1 := by
    intro f hf r
    induction r with
    | zero => exact (hT.deriv l f hf).1
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact hx l _ ih
  have homogeneous_poly_deriv_at_zero : ∀ {f : K}, f ∈ Γ → ∀ {r : ℕ}, r ≤ L →
      P.x (.inr l) ((⇑𝓑.D)^[r] f) ∈ S'.V (Pi.single l (r : ℤ)) 1 0 := by
    intro f hf r hr
    obtain ⟨hA, boolean_component_weight⟩ := hz.mem (.inr l) _ (tower_growth_result hf r)
    exact ⟨hA, by rw [boolean_component_weight]; exact (hT.deriv l f hf).2 r hr⟩
  have hcst : ∀ {c : F}, critical_value_set 𝓑 q c → c ∈ S.V 0 1 0 := by
    intro c hc
    have hf := hΓ.2.2.2.2.2 c hc
    have h := (hT.deriv l _ hf).2 0 (Nat.zero_le _)
    rw [Function.iterate_zero, id, ((auxiliary_inequality_main_result F K).1 (x l)).choose_spec.2.1 c] at h
    simpa using h
  have house_one_le_one_house_function_and_theta_polynomials : (1 : P.L) ∈ S'.V (Pi.single l 1) 1 0 := by
    have h := homogeneous_poly_deriv_at_zero hΓ.1 (r := 1) (by omega)
    simpa [𝓑.det_t_eq_one] using h
  have hK : ∀ j, Φ.matrix_of_element (Y.kernel (.inl j)) a b ∈ S'.V 0 1 0 := by
    intro j
    rw [hΦ]
    obtain ⟨φ, hφ, hc, hinv⟩ := (auxiliary_inequality_main_result F K).1 (q j)
    have ht := ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
    have hE : algebraMap F K (e : F) ∈ (q j).1 := (q j).2.1 _
    have hden : algebraMap F K (e : F) - 𝓑.t ∈ (q j).1 := sub_mem hE ht
    have h_forall_k_j : valuation_apply_x (q j) (algebraMap F K (e : F) - 𝓑.t) ≠ 0 := by
      have e1 : (⟨_, hden⟩ : (q j).1) = ⟨_, hE⟩ - ⟨𝓑.t, ht⟩ := rfl
      rw [← hφ ⟨_, hden⟩, e1, map_sub, hφ, hφ, hc]
      exact sub_ne_zero.2 (hN.2.1 j e he).symm
    have hnum : ∑ l', 𝓑.dual l' * algebraMap F K ((𝓑.table l' b a).eval (e : F)) ∈ (q j).1 :=
      sum_mem fun l' _ => mul_mem ((hPl j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l', rfl⟩)))).1 ((q j).2.1 _)
    have hf : dual_basis_coefficient 𝓑 e a b ∈ (q j).1 := by
      rw [dual_basis_coefficient, div_eq_mul_inv]
      exact mul_mem hnum (hinv _ h_forall_k_j)
    obtain ⟨hA, boolean_component_weight⟩ := hz.mem (.inl j) _ hf
    refine ⟨hA, ?_⟩
    rw [boolean_component_weight]
    exact hcst (Or.inl ⟨j, _, Or.inr (Or.inr (Or.inr ⟨e, he, a, b, rfl⟩)), rfl⟩)
  have homogeneous_submodule_as_span : ∀ j, (P.pd (.inr l))^[n] (transition_coefficient_heights_valuations_kahler P l j) ∈ S'.V (Pi.single l (n : ℤ)) 1 0 := by
    intro j
    rw [iterated_partial_derivative_expansion]
    have hs : ∀ a', (⇑𝓑.D)^[n] (𝓑.s a') ∈ (x l).1 := fun a' => tower_growth_result (hΓ.2.2.1 a') n
    have log_height_bound_2 : ∀ a', P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a')) ∈ z.A ∧
        z.val (P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a'))) = valuation_apply_x (x l) ((⇑𝓑.D)^[n] (𝓑.s a')) :=
      fun a' => hz.mem (.inr l) _ (hs a')
    have hmem : ∀ a' ∈ (univ : Finset 𝓑.witt_polynomial_data_index_type), P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a')) *
        (Matrix.of fun j b => one_point_coords P (.inl j) b)⁻¹ a' j ∈ z.A :=
      fun a' _ => z.A.mul_mem (log_height_bound_2 a').1 (approx_relation_matrix_inverse hPl hN hz a' j).1
    obtain ⟨hsA, integrality_under_hasse_derivative_property⟩ := val_sum_on_A z _ _ hmem
    refine ⟨hsA, ?_⟩
    rw [integrality_under_hasse_derivative_property]
    have iterated_derivative_basis : (⇑𝓑.D)^[n] (basis_sum_coefficient 𝓑 q j) =
        ∑ a', (⇑𝓑.D)^[n] (𝓑.s a') * algebraMap F K (inverse_basis_transition_matrix 𝓑 q a' j) := by
      rw [basis_sum_coefficient, iterate_derivation_sum]
      refine sum_congr rfl fun a' _ => ?_
      rw [mul_comm, iterated_derivation_mul_constant_valuation_ring_hom_and_derivations _ (Derivation.map_algebraMap _ _)]
    have complex_sign_to_zmod2 : ∑ a', z.val (P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a')) *
        (Matrix.of fun j b => one_point_coords P (.inl j) b)⁻¹ a' j) = valuation_apply_x (x l) ((⇑𝓑.D)^[n] (basis_sum_coefficient 𝓑 q j)) := by
      rw [iterated_derivative_basis, valuation_additive_linearity auxiliary_inequality_main_result (x l) _ _ _ hs]
      refine sum_congr rfl fun a' _ => ?_
      rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (log_height_bound_2 a').1 (approx_relation_matrix_inverse hPl hN hz a' j).1, (log_height_bound_2 a').2, (approx_relation_matrix_inverse hPl hN hz a' j).2]
    rw [complex_sign_to_zmod2]
    exact (hT.deriv l _ (hΓ.2.2.2.1 j).1).2 n (by omega)
  have hentry := congrFun (congrFun (bounded_height_framework.valuation_transcendence_main.alias_of_additive_on_finite_sum F K 𝓑 M P Y e Φ l n) a) b
  rw [hentry]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.sum_apply, smul_eq_mul]
  rw [Rat.smul_def]
  push_cast
  have hsplit : (P.pd (.inr l))^[n] (Φ.matrix_of_element (Y.kernel (.inr l)) a b) -
      ∑ j, (P.pd (.inr l))^[n] (transition_coefficient_heights_valuations_kahler P l j) * Φ.matrix_of_element (Y.kernel (.inl j)) a b =
      (P.pd (.inr l))^[n] (Φ.matrix_of_element (Y.kernel (.inr l)) a b) * 1 +
        -∑ j, (P.pd (.inr l))^[n] (transition_coefficient_heights_valuations_kahler P l j) * Φ.matrix_of_element (Y.kernel (.inl j)) a b * 1 := by
    simp [sub_eq_add_neg]
  rw [hsplit]
  have hA : (P.pd (.inr l))^[n] (Φ.matrix_of_element (Y.kernel (.inr l)) a b) * 1 ∈
      S'.V (Pi.single l ((n : ℤ) + 1)) 3 (Fintype.card 𝓑.witt_polynomial_data_index_type) := by
    rw [hΦ, pd_iterate_on_x]
    exact valuation_set_monotone_valuation_set_properties S' (S'.mul_mem _ _ _ _ _ _ _ _ (homogeneous_poly_deriv_at_zero (hΓ.2.2.2.2.1 e he a b) (r := n) (by omega)) house_one_le_one_house_function_and_theta_polynomials)
      (Pi.single_add l _ _).symm (by norm_num) (by omega)
  have hB : ∑ j, (P.pd (.inr l))^[n] (transition_coefficient_heights_valuations_kahler P l j) * Φ.matrix_of_element (Y.kernel (.inl j)) a b * 1 ∈
      S'.V (Pi.single l ((n : ℤ) + 1)) 3 (Fintype.card 𝓑.witt_polynomial_data_index_type) := by
    have h := (global_height P.L M L S').1 𝓑.witt_polynomial_data_index_type univ
      (fun j => (P.pd (.inr l))^[n] (transition_coefficient_heights_valuations_kahler P l j) * Φ.matrix_of_element (Y.kernel (.inl j)) a b * 1)
      (Pi.single l (n : ℤ) + 0 + Pi.single l 1) 3 0 (Fintype.card 𝓑.witt_polynomial_data_index_type)
      (by rw [card_univ]; exact (Nat.lt_two_pow_self).le)
      (fun j _ => valuation_set_monotone_valuation_set_properties S' (S'.mul_mem _ _ _ _ _ _ _ _ (S'.mul_mem _ _ _ _ _ _ _ _ (homogeneous_submodule_as_span j) (hK j)) house_one_le_one_house_function_and_theta_polynomials)
        rfl (by norm_num) le_rfl)
    exact valuation_set_monotone_valuation_set_properties S' h (by rw [add_zero, ← Pi.single_add]) le_rfl (by omega)
  have hsum := S'.add_mem _ _ _ _ _ hA (S'.neg_mem _ _ _ _ hB)
  have hfac := factorial_inv_in_filtration S' (j := n) (by omega)
  exact valuation_set_monotone_valuation_set_properties S' (S'.mul_mem _ _ _ _ _ _ _ _ hfac hsum) (zero_add _) (by norm_num) (by omega)

end valuation_height_bounds_4.heights_valuations_kahler
