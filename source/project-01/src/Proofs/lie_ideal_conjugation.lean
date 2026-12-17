import Mathlib
import Proofs.period_matrix_transforms
import Proofs.tau_matrix_decomposition
import Proofs.symplectic_mobius_action
import Proofs.matrix_linear_map_lift
import Proofs.matrix_tor_preserves
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def perm_preserves_agreement_sets (a b : real_matrix g ℚ) (𝔩 coset_elem : Lie g) : Prop := ∀ A, A ∈ 𝔩 ↔ a * A * b ∈ coset_elem

private def lie_ideal_conjugation (c d : real_matrix g ℚ) (hdc : d * c = 1) (𝔩 : Lie g) : Lie g where
  carrier := {A | c * A * d ∈ 𝔩}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, mul_add, add_mul] at *
    exact add_mem hx hy
  zero_mem' := by simp
  smul_mem' := by
    intro r x hx
    simp only [Set.mem_ofPred_eq, mul_smul_comm, smul_mul_assoc] at *
    exact 𝔩.smul_mem r hx
  lie_mem' := by
    intro x y hx hy
    have hl := 𝔩.lie_mem hx hy
    simp only [Set.mem_ofPred_eq, Ring.lie_def] at *
    convert hl using 1
    simp only [mul_sub, sub_mul, mul_assoc]
    congr 2 <;> simp only [← mul_assoc d c, hdc, one_mul, ← mul_assoc]

private lemma conjugation_relation_exists (a b : real_matrix g ℚ) (hba : b * a = 1) (coset_elem : Lie g) :
    perm_preserves_agreement_sets a b (lie_ideal_conjugation a b hba coset_elem) coset_elem := fun _ => Iff.rfl

private lemma conjugation_relation_symmetric {a b : real_matrix g ℚ} (hab : a * b = 1) {𝔩 coset_elem : Lie g}
    (h : perm_preserves_agreement_sets a b 𝔩 coset_elem) : perm_preserves_agreement_sets b a coset_elem 𝔩 := by
  intro B
  rw [h]
  have : a * (b * B * a) * b = B := by
    simp only [← mul_assoc, hab, one_mul]
    rw [mul_assoc, hab, mul_one]
  rw [this]

private lemma exists_witness_for_transform {a b : real_matrix g ℚ} (hab : a * b = 1) (hba : b * a = 1) (𝔩 : Lie g) :
    ∃ coset_elem, perm_preserves_agreement_sets a b 𝔩 coset_elem :=
  ⟨lie_ideal_conjugation b a hab 𝔩, conjugation_relation_symmetric hba (conjugation_relation_exists b a hab 𝔩)⟩

private lemma toR_preserves_matrix_mul (A B : real_matrix g ℚ) : toR (A * B) = toR A * toR B :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private lemma toR_preserves_one_matrix_quadratic_form_bounds : toR (1 : real_matrix g ℚ) = 1 :=
  Matrix.map_one _ Rat.cast_zero Rat.cast_one

private lemma toR_mul_inv_eq_one {a b : real_matrix g ℚ} (hab : a * b = 1) : toR a * toR b = 1 := by
  rw [← toR_preserves_matrix_mul, hab, toR_preserves_one_matrix_quadratic_form_bounds]

private lemma conjugation_maps_eigenspace {a b : real_matrix g ℚ} {𝔩 coset_elem : Lie g} (h : perm_preserves_agreement_sets a b 𝔩 coset_elem) {Y : real_matrix g ℝ}
    (hY : Y ∈ real_span_lie 𝔩) : toR a * Y * toR b ∈ real_span_lie coset_elem := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hA' : a * A * b ∈ coset_elem := (h A).1 hA
    have : toR a * A.map (Rat.cast : ℚ → ℝ) * toR b = toR (a * A * b) := by
      rw [toR_preserves_matrix_mul, toR_preserves_matrix_mul]; rfl
    rw [this]
    exact Submodule.subset_span ⟨_, hA', rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ r hx

private lemma residue_map_eq_zero_iff_not_unit {a b : real_matrix g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 coset_elem : Lie g}
    (h : perm_preserves_agreement_sets a b 𝔩 coset_elem) (Y : real_matrix g ℝ) : Y ∈ real_span_lie 𝔩 ↔ toR a * Y * toR b ∈ real_span_lie coset_elem := by
  refine ⟨conjugation_maps_eigenspace h, fun hY => ?_⟩
  have := conjugation_maps_eigenspace (conjugation_relation_symmetric hab h) hY
  have h_mul_inv_eq_one := toR_mul_inv_eq_one hba
  rwa [← mul_assoc, ← mul_assoc, h_mul_inv_eq_one, one_mul, mul_assoc, h_mul_inv_eq_one, mul_one] at this

private lemma symplectic_conjugation_preserves_property_matrix_quadratic_form_bounds_2 {a b : real_matrix g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {A : real_matrix g ℚ} (hA : subring_second_projection_condition A) : subring_second_projection_condition (a * A * b) := by
  have left_kernel_of_one_minus_eps : aᵀ * J (Fin g) ℚ * a = J (Fin g) ℚ := SymplecticGroup.mem_iff'.1 ha
  have hbt : bᵀ * aᵀ = 1 := by rw [← transpose_mul, hab, transpose_one]
  unfold subring_second_projection_condition at hA ⊢
  have key : aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a = 0 := by
    have e1 : aᵀ * (a * A * b)ᵀ = Aᵀ * aᵀ := by
      rw [← transpose_mul, ← transpose_mul, mul_assoc, mul_assoc, hba, mul_one]
    have e2 : (a * A * b) * a = a * A := by rw [mul_assoc, hba, mul_one]
    calc aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a
        = (aᵀ * (a * A * b)ᵀ) * J (Fin g) ℚ * a + aᵀ * J (Fin g) ℚ * ((a * A * b) * a) := by
          simp only [mul_add, add_mul, mul_assoc]
      _ = Aᵀ * (aᵀ * J (Fin g) ℚ * a) + (aᵀ * J (Fin g) ℚ * a) * A := by
          rw [e1, e2]; simp only [mul_assoc]
      _ = 0 := by rw [left_kernel_of_one_minus_eps, hA]
  calc (a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)
      = bᵀ * (aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a) * b := by
        rw [← mul_assoc bᵀ, ← mul_assoc bᵀ, hbt, one_mul, mul_assoc _ a b, hab, mul_one]
    _ = 0 := by rw [key, mul_zero, zero_mul]

private def conjugation_linear_equiv {K : Type} [Field K] (a b : real_matrix g K) (hab : a * b = 1) (hba : b * a = 1) :
    real_matrix g K ≃ₗ[K] real_matrix g K where
  toFun Y := a * Y * b
  invFun Y := b * Y * a
  map_add' x y := by simp only [mul_add, add_mul]
  map_smul' r x := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
  left_inv x := by
    simp only [← mul_assoc, hba, one_mul]
    rw [mul_assoc, hba, mul_one]
  right_inv x := by
    simp only [← mul_assoc, hab, one_mul]
    rw [mul_assoc, hab, mul_one]

private lemma finrank_eq_under_linear_equiv {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] V) (p q : Submodule K V) (h : ∀ x, x ∈ p ↔ e x ∈ q) :
    Module.finrank K q = Module.finrank K p := by
  have : p.map (e : V →ₗ[K] V) = q := by
    ext x
    rw [Submodule.mem_map_equiv, h, LinearEquiv.apply_symm_apply]
  rw [← this]
  exact LinearEquiv.finrank_map_eq e p

private lemma conjugation_preserves_eigenspace_real {A B : real_matrix g ℝ} (hBA : B * A = 1) {τ τ' : valuation_ring_structure g}
    (hcx : cast_to_complex τ' = A * cast_to_complex τ * B) (Y : real_matrix g ℝ) : Y ∈ P_monotone_decreasing τ ↔ A * Y * B ∈ P_monotone_decreasing τ' := by
  simp only [P_monotone_decreasing, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, hcx]
  have e : A * cast_to_complex τ * B * (A * Y * B) + A * Y * B * (A * cast_to_complex τ * B) =
      A * (cast_to_complex τ * Y + Y * cast_to_complex τ) * B := by
    simp only [mul_add, add_mul, mul_assoc]
    congr 2 <;> simp only [← mul_assoc B A, hBA, one_mul, ← mul_assoc]
  rw [e]
  constructor
  · intro h0; rw [h0, mul_zero, zero_mul]
  · intro h0
    have := congrArg (fun Z => B * Z * A) h0
    simpa only [← mul_assoc, hBA, one_mul, mul_assoc _ B A, mul_zero, zero_mul, mul_one] using this

private lemma conjugation_mul_product {K : Type} [Field K] {A B : real_matrix g K} (hBA : B * A = 1) (X Y : real_matrix g K) :
    A * X * B * (A * Y * B) = A * (X * Y) * B := by
  simp only [mul_assoc]
  rw [← mul_assoc B A, hBA, one_mul]

private lemma conjugation_inverse_simplification {K : Type} [Field K] {A B : real_matrix g K} (hAB : A * B = 1) (X : real_matrix g K) :
    A * (B * X * A) * B = X := by
  simp only [← mul_assoc, hAB, one_mul]
  rw [mul_assoc, hAB, mul_one]

private lemma trace_invariant_under_conjugation_matrix_quadratic_form_bounds {K : Type} [Field K] {A B : real_matrix g K} (hBA : B * A = 1) (X : real_matrix g K) :
    (A * X * B).trace = X.trace := by
  rw [trace_mul_comm, ← mul_assoc, hBA, one_mul]

private lemma toR_preserves_triple_product (a b X : real_matrix g ℚ) : toR (a * X * b) = toR a * toR X * toR b := by
  rw [toR_preserves_matrix_mul, toR_preserves_matrix_mul]

private lemma conjugation_preserves_lattice_eval {a b : real_matrix g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 coset_elem : Lie g}
    (h : perm_preserves_agreement_sets a b 𝔩 coset_elem) {τ τ' : valuation_ring_structure g} (hcx : cast_to_complex τ' = toR a * cast_to_complex τ * toR b) :
    ex_mem_degree_sum coset_elem τ' = ex_mem_degree_sum 𝔩 τ := by
  unfold ex_mem_degree_sum
  rw [finrank_eq_under_linear_equiv (conjugation_linear_equiv (toR a) (toR b) (toR_mul_inv_eq_one hab) (toR_mul_inv_eq_one hba))
    (real_span_lie 𝔩 ⊓ P_monotone_decreasing τ) (real_span_lie coset_elem ⊓ P_monotone_decreasing τ')]
  intro Y
  rw [Submodule.mem_inf, Submodule.mem_inf, residue_map_eq_zero_iff_not_unit hab hba h Y, conjugation_preserves_eigenspace_real (toR_mul_inv_eq_one hba) hcx Y]
  rfl

private lemma conjugate_lie_algebras_same_rank {a b : real_matrix g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 coset_elem : Lie g}
    (h : perm_preserves_agreement_sets a b 𝔩 coset_elem) : Module.finrank ℚ coset_elem = Module.finrank ℚ 𝔩 :=
  finrank_eq_under_linear_equiv (conjugation_linear_equiv a b hab hba) 𝔩.toSubmodule coset_elem.toSubmodule h

private lemma mem_lattice_iff_all_containing_lie (τ : valuation_ring_structure g) (A : real_matrix g ℚ) : A ∈ minimal_sub_object τ ↔ ∀ 𝔥 : Lie g, cast_to_complex τ ∈ real_span_lie 𝔥 → A ∈ 𝔥 := by
  rw [minimal_sub_object, ← SetLike.mem_coe, LieSubalgebra.coe_sInf]
  simp

private lemma conjugation_relates_lattices {a b : real_matrix g ℚ} (hab : a * b = 1) (hba : b * a = 1) {τ τ' : valuation_ring_structure g}
    (hcx : cast_to_complex τ' = toR a * cast_to_complex τ * toR b) : perm_preserves_agreement_sets a b (minimal_sub_object τ) (minimal_sub_object τ') := by
  intro A
  rw [mem_lattice_iff_all_containing_lie, mem_lattice_iff_all_containing_lie]
  constructor
  · intro hA witness_lie h_intro_hyp
    have hc := conjugation_relation_exists a b hba witness_lie
    exact (hc A).1 (hA _ ((residue_map_eq_zero_iff_not_unit hab hba hc _).2 (hcx ▸ h_intro_hyp)))
  · intro hA 𝔥 h_intro_114
    obtain ⟨witness_lie, hc⟩ := exists_witness_for_transform hab hba 𝔥
    exact (hc A).2 (hA witness_lie (hcx ▸ conjugation_maps_eigenspace hc h_intro_114))

private lemma symplectic_conjugation_preserves_property_matrix_quadratic_form_bounds_3 {a b : real_matrix g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ)
    (hb : b ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1) (hba : b * a = 1) {τ τ' : valuation_ring_structure g}
    (hτ' : τ' ∈ symm_implies g) (hcx : cast_to_complex τ' = toR a * cast_to_complex τ * toR b) (hτ : trivial_ad_span_condition τ) : trivial_ad_span_condition τ' := by
  obtain ⟨-, t, ht, homogeneous_component_mul_of_homogeneous⟩ := hτ
  refine ⟨hτ', a * t * b, symplectic_conjugation_preserves_property_matrix_quadratic_form_bounds_2 ha hab hba ht, fun A hA h_extra_37 => ?_⟩
  have h_poly_coeff_nonneg : subring_second_projection_condition (b * A * a) := symplectic_conjugation_preserves_property_matrix_quadratic_form_bounds_2 hb hba hab hA
  have hcomm : b * A * a * t = t * (b * A * a) := by
    calc b * A * a * t = b * (A * (a * t * b)) * a := by simp only [mul_assoc, hba, mul_one]
      _ = b * ((a * t * b) * A) * a := by rw [h_extra_37]
      _ = t * (b * A * a) := by
        simp only [mul_assoc]
        rw [← mul_assoc b a, hba, one_mul]
  have h0 := homogeneous_component_mul_of_homogeneous _ h_poly_coeff_nonneg hcomm
  have hA : toR A = toR a * toR (b * A * a) * toR b := by
    rw [← toR_preserves_triple_product, conjugation_inverse_simplification hab]
  rw [hcx, hA, conjugation_mul_product (toR_mul_inv_eq_one hba), conjugation_mul_product (toR_mul_inv_eq_one hba), h0]

private lemma int_to_rat_mul (A B : real_matrix g ℤ) : int_to_rat_matrix (A * B) = int_to_rat_matrix A * int_to_rat_matrix B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma ring_hom_one_matrix_quadratic_form_bounds_2 : int_to_rat_matrix (1 : real_matrix g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma conjugation_preserves_lattice_index {a b : real_matrix g ℤ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 coset_elem : Lie g}
    (h : perm_preserves_agreement_sets (int_to_rat_matrix a) (int_to_rat_matrix b) 𝔩 coset_elem) (N : ℕ) (hN : is_dense_orbit_condition (𝔩 : Set (real_matrix g ℚ)) N) :
    is_dense_orbit_condition (coset_elem : Set (real_matrix g ℚ)) N := by
  have h_matrix_mul_inv : int_to_rat_matrix a * int_to_rat_matrix b = 1 := by rw [← int_to_rat_mul, hab, ring_hom_one_matrix_quadratic_form_bounds_2]
  have h_matrix_inverse : int_to_rat_matrix b * int_to_rat_matrix a = 1 := by rw [← int_to_rat_mul, hba, ring_hom_one_matrix_quadratic_form_bounds_2]
  obtain ⟨hN, hD⟩ := hN
  refine ⟨hN, fun A => ?_⟩
  obtain ⟨B₀, hB₀, hY⟩ := hD (b * A * a)
  refine ⟨a * B₀ * b, ?_, fun Y hY' => ?_⟩
  · rw [int_to_rat_mul, int_to_rat_mul]
    exact (h _).1 hB₀
  · have h_trace_mem : int_to_rat_matrix b * Y * int_to_rat_matrix a ∈ 𝔩 := (conjugation_relation_symmetric h_matrix_mul_inv h Y).1 hY'
    have e₁ : int_to_rat_matrix a * ((N : ℚ) • int_to_rat_matrix (b * A * a) - int_to_rat_matrix B₀) * int_to_rat_matrix b =
        (N : ℚ) • int_to_rat_matrix A - int_to_rat_matrix (a * B₀ * b) := by
      simp only [int_to_rat_mul]
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, conjugation_inverse_simplification h_matrix_mul_inv]
    have e : ((N : ℚ) • int_to_rat_matrix A - int_to_rat_matrix (a * B₀ * b)) * Y = int_to_rat_matrix a *
        ((((N : ℚ) • int_to_rat_matrix (b * A * a) - int_to_rat_matrix B₀) * (int_to_rat_matrix b * Y * int_to_rat_matrix a))) * int_to_rat_matrix b := by
      rw [← conjugation_mul_product h_matrix_inverse, e₁, conjugation_inverse_simplification h_matrix_mul_inv]
    rw [e, trace_invariant_under_conjugation_matrix_quadratic_form_bounds h_matrix_inverse]
    exact hY _ h_trace_mem

private lemma symplectic_conjugation_preserves_lie_property {a b : real_matrix g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 coset_elem : Lie g} (h : perm_preserves_agreement_sets a b 𝔩 coset_elem) (homogeneous_submodule_as_span : anti_commuting_with_J 𝔩) : anti_commuting_with_J coset_elem := by
  intro B hB
  have := symplectic_conjugation_preserves_property_matrix_quadratic_form_bounds_2 ha hab hba (homogeneous_submodule_as_span _ ((conjugation_relation_symmetric hab h B).1 hB))
  rwa [conjugation_inverse_simplification hab] at this

private lemma symplectic_conjugation_preserves_lattice_property_matrix_quadratic_form_bounds_2 {a b : real_matrix g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 coset_elem : Lie g} (h : perm_preserves_agreement_sets a b 𝔩 coset_elem) {τ τ' : valuation_ring_structure g} (hτ' : τ' ∈ symm_implies g)
    (hcx : cast_to_complex τ' = toR a * cast_to_complex τ * toR b) (hN : compatible_tau_lie 𝔩 τ) : compatible_tau_lie coset_elem τ' := by
  obtain ⟨-, homogeneous_submodule_as_span, hn⟩ := hN
  refine ⟨hτ', symplectic_conjugation_preserves_lie_property ha hab hba h homogeneous_submodule_as_span, fun B hB => ?_⟩
  have hB₀ := (conjugation_relation_symmetric hab h B).1 hB
  have hB : toR B = toR a * toR (b * B * a) * toR b := by
    rw [← toR_preserves_triple_product, conjugation_inverse_simplification hab]
  have e : cast_to_complex τ' * toR B - toR B * cast_to_complex τ' =
      toR a * (cast_to_complex τ * toR (b * B * a) - toR (b * B * a) * cast_to_complex τ) * toR b := by
    rw [hcx, hB, conjugation_mul_product (toR_mul_inv_eq_one hba), conjugation_mul_product (toR_mul_inv_eq_one hba), mul_sub, sub_mul]
  rw [e]
  exact conjugation_maps_eigenspace h (hn _ hB₀)

private lemma symplectic_conjugation_preserves_lattice_property_matrix_quadratic_form_bounds_3 {a b : real_matrix g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 coset_elem : Lie g} (h : perm_preserves_agreement_sets a b 𝔩 coset_elem) {τ τ' : valuation_ring_structure g} (hτ' : τ' ∈ symm_implies g)
    (hcx : cast_to_complex τ' = toR a * cast_to_complex τ * toR b) (hT : stewart_theorem_identity 𝔩 τ) : stewart_theorem_identity coset_elem τ' := by
  refine ⟨symplectic_conjugation_preserves_lattice_property_matrix_quadratic_form_bounds_2 ha hab hba h hτ' hcx hT.1, fun 𝔪 h_ne_top_2 => ?_⟩
  have hc := conjugation_relation_exists a b hba 𝔪
  have hle : real_span_lie 𝔩 ⊓ P_monotone_decreasing τ ≤ real_span_lie (lie_ideal_conjugation a b hba 𝔪) := by
    intro Y hY
    rw [Submodule.mem_inf] at hY
    exact (residue_map_eq_zero_iff_not_unit hab hba hc Y).2
      (h_ne_top_2 (Submodule.mem_inf.2 ⟨conjugation_maps_eigenspace h hY.1, (conjugation_preserves_eigenspace_real (toR_mul_inv_eq_one hba) hcx Y).1 hY.2⟩))
  intro B hB
  have := (hc _).1 (hT.2 _ hle ((conjugation_relation_symmetric hab h B).1 hB))
  rwa [conjugation_inverse_simplification hab] at this

private lemma symplectic_conjugation_preserves_lattice_property_matrix_quadratic_form_bounds_4 {a b : real_matrix g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 coset_elem : Lie g} (h : perm_preserves_agreement_sets a b 𝔩 coset_elem) {τ τ' : valuation_ring_structure g} (hτ' : τ' ∈ symm_implies g)
    (hcx : cast_to_complex τ' = toR a * cast_to_complex τ * toR b) (hA : good_sequence_properties 𝔩 τ) : good_sequence_properties coset_elem τ' :=
  ⟨hτ', symplectic_conjugation_preserves_lie_property ha hab hba h hA.2.1, hcx ▸ conjugation_maps_eigenspace h hA.2.2⟩

theorem symplectic_group_preserves_slices : axiom_equivariance := by
  intro g α hα
  have hu : IsUnit α.det := SymplecticGroup.symplectic_det hα
  have hab : α * α⁻¹ = 1 := mul_nonsing_inv α hu
  have hba : α⁻¹ * α = 1 := nonsing_inv_mul α hu
  have hβ : α⁻¹ ∈ symplecticGroup (Fin g) ℚ := by
    have := (⟨α, hα⟩ : symplecticGroup (Fin g) ℚ)⁻¹.2
    rwa [SymplecticGroup.coe_inv'] at this
  obtain ⟨-, -, house_one_le_one_house_function_and_theta_polynomials, hact⟩ := helper_lemma g
  have hR : (toR α)⁻¹ = toR α⁻¹ := inv_eq_right_inv (toR_mul_inv_eq_one hab)
  have hcx : ∀ τ ∈ symm_implies g, mobius_transform_matrix_quadratic_form_bounds α τ ∈ symm_implies g ∧ cast_to_complex (mobius_transform_matrix_quadratic_form_bounds α τ) = toR α * cast_to_complex τ * toR α⁻¹ := by
    intro τ hτ
    obtain ⟨h1, h2, -⟩ := (hact α hα).2 τ hτ
    exact ⟨h1, by rw [h2, hR]⟩
  refine ⟨exists_witness_for_transform hab hba, fun τ hτ => ?_, fun 𝔩 coset_elem h => ?_⟩
  · obtain ⟨hs, hc⟩ := hcx τ hτ
    have hm := conjugation_relates_lattices hab hba hc
    exact ⟨hm, conjugation_preserves_lattice_eval hab hba hm hc, symplectic_conjugation_preserves_property_matrix_quadratic_form_bounds_3 hα hβ hab hba hs hc⟩
  refine ⟨conjugate_lie_algebras_same_rank hab hba h, fun γ hγ N hN => ?_, fun τ hτ => ?_⟩
  · have h1 : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    have h2 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    have hq : int_to_rat_matrix (γ⁻¹).1 = α⁻¹ := by
      rw [hγ]
      exact (inv_eq_right_inv (by rw [← int_to_rat_mul, h1, ring_hom_one_matrix_quadratic_form_bounds_2])).symm
    refine conjugation_preserves_lattice_index h1 h2 ?_ N hN
    rw [← hγ, hq]
    exact h
  obtain ⟨hs, hc⟩ := hcx τ hτ
  refine ⟨symplectic_conjugation_preserves_lattice_property_matrix_quadratic_form_bounds_2 hα hab hba h hs hc, symplectic_conjugation_preserves_lattice_property_matrix_quadratic_form_bounds_3 hα hab hba h hs hc,
    symplectic_conjugation_preserves_lattice_property_matrix_quadratic_form_bounds_4 hα hab hba h hs hc, ?_, conjugation_preserves_lattice_eval hab hba h hc⟩
  ext τ₂
  constructor
  · rintro ⟨τ₁, ⟨hτ₁, hd⟩, rfl⟩
    obtain ⟨hs₁, hc₁⟩ := hcx τ₁ hτ₁
    refine ⟨hs₁, ?_⟩
    rw [hc₁, hc, ← sub_mul, ← mul_sub]
    exact conjugation_maps_eigenspace h hd
  · rintro ⟨hτ₂, hd⟩
    obtain ⟨hs₁, -, hcomp⟩ := (hact α⁻¹ hβ).2 τ₂ hτ₂
    have heq : mobius_transform_matrix_quadratic_form_bounds α (mobius_transform_matrix_quadratic_form_bounds α⁻¹ τ₂) = τ₂ := by
      rw [← hcomp α hα, hab, (house_one_le_one_house_function_and_theta_polynomials τ₂).1]
    refine ⟨mobius_transform_matrix_quadratic_form_bounds α⁻¹ τ₂, ⟨hs₁, ?_⟩, heq⟩
    rw [residue_map_eq_zero_iff_not_unit hab hba h, mul_sub, sub_mul, ← (hcx _ hs₁).2, heq, ← hc]
    exact hd

end matrix_quadratic_form_bounds
