import Mathlib
import Proofs.galois_subgroup_conditions

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral
open Matrix almost_complex_lattice_automorphic.L Module
open almost_complex_lattice_automorphic.lie_adjugation_intertwining (is_symplectic_form top_divides_y0 is_ad_invariant unit_coefficient_in_valuation_ring)

section
variable {n : ℕ}

theorem adj_base_change {L : structure_alt_jac n} (K : Type) [Field K] [CharZero K] :
    transpose_relation L K = (transpose_relation L ℚ).map (Rat.castHom K) := by
  ext i j
  simp [transpose_relation]

theorem adj_det_nonzero (D : data_bundle_almost_complex_lattice_automorphic) (K : Type) [Field K] [CharZero K] : (transpose_relation D.L K).det ≠ 0 := by
  have hR : (transpose_relation D.L ℚ).det ≠ 0 := by
    intro h0
    have h1 : (transpose_relation D.L ℝ).det = 0 := by
      rw [adj_base_change (L := D.L) ℝ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    have := D.mem.2.det_pos
    rw [det_neg, det_mul, h1] at this
    simp at this
  rw [adj_base_change (L := D.L) K, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero _).2 hR

theorem trace_form_nondegenerate_valuation_integrality_spectral (D : data_bundle_almost_complex_lattice_automorphic) {K : Type} [Field K] [CharZero K] (u : vec_2 D.n K)
    (h : ∀ y, (ad D.L K u * ad D.L K y).trace = 0) : u = 0 := by
  have boolean_component_weight : u ᵥ* transpose_relation D.L K = 0 := by
    ext j
    have := h (Pi.single j 1)
    rw [← ad_trace_bilinear_form, dotProduct_mulVec, dotProduct_single, mul_one] at this
    simpa using this
  exact eq_zero_of_vecMul_eq_zero (adj_det_nonzero D K) boolean_component_weight

theorem central_elem_adjoint_commutes {L : structure_alt_jac n} {K : Type} [Field K] (μ : sq_matrix n K) (hμ : ∀ z, μ * ad L K z = ad L K z * μ)
    (x : vec_2 n K) : ad L K (μ *ᵥ x) = μ * ad L K x := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro z
  simp only [Matrix.toLin'_apply]
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, ← hμ z, ← mulVec_mulVec, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie x z, mulVec_neg]

theorem cartan_elem_commutes_with_weight (D : data_bundle_almost_complex_lattice_automorphic) (𝔱 : nat_le_mul_class D.n) (δ : sq_matrix D.n ℚ) (hc : D.exists_commute 𝔱 = 𝔱) (hδ : Lie.is_good_transform D.L δ)
    (hf : ∀ a ∈ 𝔱, δ *ᵥ a = a) (ω : sq_matrix D.n ℚ) (hω : ω ∈ W.commutant_of_lie_element D) : δ * ω = ω * δ := by
  have h_mem_z_a : ∀ t, t ∈ 𝔱 ↔ ∀ x ∈ 𝔱, ad D.L ℚ x *ᵥ t = 0 := by
    intro t
    conv_lhs => rw [← hc]
    simp [data_bundle_almost_complex_lattice_automorphic.exists_commute, Submodule.mem_iInf]
  obtain ⟨δ', e⟩ := hδ.1.exists_right_inv
  have e' : δ' * δ = 1 := mul_eq_one_comm.1 e
  have hm : parabolic_automorphism_structure D.L δ := hδ.2
  have hm' : parabolic_automorphism_structure D.L δ' := hm.action_preserves_membership e
  have h_omega_ge_half : ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω := hω
  set μ := δ * ω * δ' - ω with hμ
  have h_homogeneous_dynamics : ∀ z, μ * ad D.L ℚ z = ad D.L ℚ z * μ := by
    intro z
    have h1 : δ * ω * δ' * ad D.L ℚ z = ad D.L ℚ z * (δ * ω * δ') := by
      rw [mul_assoc, hm' z, ← mul_assoc, mul_assoc δ, h_omega_ge_half, ← mul_assoc, hm, mulVec_mulVec, e, one_mulVec]
      simp only [mul_assoc]
    rw [hμ, sub_mul, mul_sub, h1, h_omega_ge_half]
  have kt : ∀ t ∈ 𝔱, μ *ᵥ t = 0 := by
    intro t ht
    have h1 : ω *ᵥ t ∈ 𝔱 := (h_mem_z_a _).2 fun x hx => by
      rw [mulVec_mulVec, ← h_omega_ge_half, ← mulVec_mulVec, (h_mem_z_a t).1 ht x hx, mulVec_zero]
    have h2 : δ' *ᵥ t = t := by rw [← hf t ht, mulVec_mulVec, e', one_mulVec, hf t ht]
    rw [hμ, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h2, hf _ h1, sub_self]
  have sq : ∀ y, μ *ᵥ μ *ᵥ y = 0 := by
    intro y
    apply kt
    refine (h_mem_z_a _).2 fun x hx => ?_
    rw [mulVec_mulVec, ← h_homogeneous_dynamics, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, mulVec_mulVec, h_homogeneous_dynamics, ← mulVec_mulVec, kt x hx,
      mulVec_zero, neg_zero]
  have mm : μ * μ = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro y
    simp only [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply, ← mulVec_mulVec]
    exact sq y
  have zero : ∀ x, μ *ᵥ x = 0 := by
    intro x
    apply trace_form_nondegenerate_valuation_integrality_spectral D
    intro y
    rw [central_elem_adjoint_commutes μ h_homogeneous_dynamics, mul_assoc]
    have c2 : μ * (ad D.L ℚ x * ad D.L ℚ y) = ad D.L ℚ x * ad D.L ℚ y * μ := by
      rw [← mul_assoc, h_homogeneous_dynamics, mul_assoc, h_homogeneous_dynamics, mul_assoc]
    have hn : IsNilpotent (μ * (ad D.L ℚ x * ad D.L ℚ y)) := by
      obtain ⟨B, hB⟩ : ∃ B, B = ad D.L ℚ x * ad D.L ℚ y := ⟨_, rfl⟩
      rw [← hB] at c2 ⊢
      refine ⟨2, ?_⟩
      calc (μ * B) ^ 2 = μ * (B * μ) * B := by rw [pow_two]; simp only [mul_assoc]
        _ = μ * (μ * B) * B := by rw [← c2]
        _ = 0 := by rw [← mul_assoc, mm, zero_mul, zero_mul]
    exact (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
  have mu_is_nonzero : μ = 0 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro y
    simpa using zero y
  have h3 : δ * ω * δ' = ω := sub_eq_zero.1 (hμ ▸ mu_is_nonzero)
  calc δ * ω = δ * ω * δ' * δ := by rw [mul_assoc (δ * ω), e', mul_one]
    _ = ω * δ := by rw [h3]

end

def adjoint_module_type {n : ℕ} (_L : structure_alt_jac n) : Type := Fin n → ℂ

section
variable {n : ℕ} (L : structure_alt_jac n)

theorem ad_apply_add_left (x y z : Fin n → ℂ) : ad L ℂ (x + y) *ᵥ z = ad L ℂ x *ᵥ z + ad L ℂ y *ᵥ z := by
  rw [ad_eq_linear_map, map_add, add_mulVec]
  rfl

theorem ad_apply_leibniz (x y z : Fin n → ℂ) :
    ad L ℂ x *ᵥ ad L ℂ y *ᵥ z = ad L ℂ (ad L ℂ x *ᵥ y) *ᵥ z + ad L ℂ y *ᵥ ad L ℂ x *ᵥ z := by
  rw [ad_antisymmetry_lie_algebra_adjoint_properties, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  abel

instance adjoint_module_add_comm_group : AddCommGroup (adjoint_module_type L) := inferInstanceAs (AddCommGroup (Fin n → ℂ))
instance adjoint_module_lie_ring : LieRing (adjoint_module_type L) :=
  { (inferInstance : AddCommGroup (adjoint_module_type L)) with
    bracket := fun x y => (ad L ℂ x *ᵥ y : Fin n → ℂ)
    add_lie := fun x y z => ad_apply_add_left L x y z
    lie_add := fun x y z => mulVec_add (ad L ℂ x) y z
    lie_self := fun x => ad_self_zero (L := L) (R := ℂ) x
    leibniz_lie := fun x y z => ad_apply_leibniz L x y z }
instance adjoint_module_module : Module ℂ (adjoint_module_type L) := inferInstanceAs (Module ℂ (Fin n → ℂ))
instance adjoint_module_lie_algebra : LieAlgebra ℂ (adjoint_module_type L) where
  lie_smul := fun c x y => mulVec_smul (ad L ℂ x) c y
instance adjoint_module_finite_dimensional : FiniteDimensional ℂ (adjoint_module_type L) := inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))

def adjoint_module_linear_equiv : (Fin n → ℂ) ≃ₗ[ℂ] adjoint_module_type L where
  toFun := id
  invFun := id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem adjoint_module_bracket_eq (x y : Fin n → ℂ) : ⁅adjoint_module_linear_equiv L x, adjoint_module_linear_equiv L y⁆ = adjoint_module_linear_equiv L (ad L ℂ x *ᵥ y) := rfl

theorem killing_form_eq_trace_valuation_integrality_spectral (x y : Fin n → ℂ) :
    killingForm ℂ (adjoint_module_type L) (adjoint_module_linear_equiv L x) (adjoint_module_linear_equiv L y) = (ad L ℂ x * ad L ℂ y).trace := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ ((Pi.basisFun ℂ (Fin n)).map (adjoint_module_linear_equiv L))]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, Basis.map_apply, Basis.map_repr]
  simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, Pi.basisFun_apply]
  rw [adjoint_module_bracket_eq, adjoint_module_bracket_eq, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, Pi.basisFun_repr, mulVec_mulVec,
    mulVec_single_one]
  rfl
end

theorem killing_form_is_killing_valuation_integrality_spectral (D : data_bundle_almost_complex_lattice_automorphic) : LieAlgebra.IsKilling ℂ (adjoint_module_type D.L) := by
  refine ⟨?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [LieSubmodule.mem_bot]
  rw [LieIdeal.mem_killingCompl] at hx
  have h0 : (adjoint_module_linear_equiv D.L).symm x = 0 := by
    apply trace_form_nondegenerate_valuation_integrality_spectral D (K := ℂ)
    intro y
    have := hx (adjoint_module_linear_equiv D.L y) (LieSubmodule.mem_top _)
    rw [← (adjoint_module_linear_equiv D.L).apply_symm_apply x, killing_form_eq_trace_valuation_integrality_spectral, Matrix.trace_mul_comm] at this
    exact this
  simpa using congrArg (adjoint_module_linear_equiv D.L) h0

instance isKilling_instance_valuation_integrality_spectral (D : data_bundle_almost_complex_lattice_automorphic) : LieAlgebra.IsKilling ℂ (adjoint_module_type D.L) := killing_form_is_killing_valuation_integrality_spectral D

section
variable (D : data_bundle_almost_complex_lattice_automorphic)
local notation "𝕍" => adjoint_module_type D.L

def atom_ideals : Set (LieIdeal ℂ 𝕍) := {I | IsAtom I}

theorem atom_ideals_finite : (atom_ideals D).Finite :=
  WellFoundedGT.finite_of_sSupIndep LieAlgebra.IsSemisimple.sSupIndep_isAtom

theorem atom_ideals_sup_is_top : sSup (atom_ideals D) = ⊤ := LieAlgebra.IsSemisimple.sSup_atoms_eq_top

theorem killing_compl_is_compl (I : LieIdeal ℂ 𝕍) : IsCompl (I : Submodule ℂ 𝕍) (I.killingCompl : Submodule ℂ 𝕍) :=
  (LieSubmodule.isCompl_toSubmodule).2 I.isCompl_killingCompl

def killing_projection (I : LieIdeal ℂ 𝕍) : 𝕍 →ₗ[ℂ] 𝕍 := Submodule.projection _ _ (killing_compl_is_compl D I)

variable {D}

theorem killing_projection_id_on_ideal {I : LieIdeal ℂ 𝕍} {x : 𝕍} (h : x ∈ I) : killing_projection D I x = x :=
  Submodule.projection_apply_of_mem_left _ h

theorem killing_projection_zero_on_compl {I : LieIdeal ℂ 𝕍} {x : 𝕍} (h : x ∈ I.killingCompl) : killing_projection D I x = 0 :=
  Submodule.projection_apply_of_mem_right _ h

theorem killing_projection_mem_ideal (I : LieIdeal ℂ 𝕍) (x : 𝕍) : killing_projection D I x ∈ I := Submodule.projection_apply_mem _ x

theorem killing_projection_residual_in_compl (I : LieIdeal ℂ 𝕍) (x : 𝕍) : x - killing_projection D I x ∈ I.killingCompl := Submodule.sub_projection_mem _ x

theorem killing_projection_bracket_compat (I : LieIdeal ℂ 𝕍) (a x : 𝕍) : killing_projection D I ⁅a, x⁆ = ⁅a, killing_projection D I x⁆ := by
  have e : x = killing_projection D I x + (x - killing_projection D I x) := by abel
  conv_lhs => rw [e, lie_add, map_add]
  rw [killing_projection_id_on_ideal (I.lie_mem (killing_projection_mem_ideal I x)), killing_projection_zero_on_compl (I.killingCompl.lie_mem (killing_projection_residual_in_compl I x)), add_zero]

theorem faithful_bracket_implies_zero {y : 𝕍} (h : ∀ z : 𝕍, ⁅y, z⁆ = 0) : y = 0 := by
  have : y ∈ LieIdeal.killingCompl ℂ 𝕍 ⊤ := by
    rw [LieIdeal.mem_killingCompl]
    intro z _
    rw [killingForm_apply_apply]
    have : LieAlgebra.ad ℂ 𝕍 y = 0 := LinearMap.ext fun w => by rw [LieAlgebra.ad_apply, h]; rfl
    rw [this, LinearMap.comp_zero, map_zero]
  rw [LieAlgebra.IsKilling.killingCompl_top_eq_bot] at this
  exact (LieSubmodule.mem_bot y).1 this

theorem distinct_atoms_orthogonal {I J : LieIdeal ℂ 𝕍} (hI : I ∈ atom_ideals D) (left_kernel_of_one_minus_eps : J ∈ atom_ideals D) (h : I ≠ J) :
    J ≤ I.killingCompl := by
  have hd : I ⊓ J = ⊥ := disjoint_iff.1 (IsAtom.disjoint_of_ne hI left_kernel_of_one_minus_eps h)
  intro y hy
  rw [LieIdeal.mem_killingCompl]
  intro x hx
  rw [killingForm_apply_apply]
  have : LieAlgebra.ad ℂ 𝕍 x ∘ₗ LieAlgebra.ad ℂ 𝕍 y = 0 := LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, LinearMap.zero_apply]
    have l1 : ⁅y, z⁆ ∈ J := by rw [← lie_skew]; exact J.neg_mem (J.lie_mem hy)
    have choice_q_H_pi_bound : ⁅x, ⁅y, z⁆⁆ ∈ I := by rw [← lie_skew]; exact I.neg_mem (I.lie_mem hx)
    have h1 : ⁅x, ⁅y, z⁆⁆ ∈ I ⊓ J := ⟨choice_q_H_pi_bound, J.lie_mem l1⟩
    rw [hd] at h1
    exact (LieSubmodule.mem_bot _).1 h1
  rw [this, map_zero]

theorem linear_map_eq_on_atoms {g h : 𝕍 →ₗ[ℂ] 𝕍} (e : ∀ K ∈ atom_ideals D, ∀ x ∈ K, g x = h x) : g = h := by
  have : (⊤ : Submodule ℂ 𝕍) ≤ LinearMap.eqLocus g h := by
    rw [← LieSubmodule.top_toSubmodule (R := ℂ) (L := 𝕍) (M := 𝕍), ← atom_ideals_sup_is_top D, LieSubmodule.sSup_toSubmodule]
    refine sSup_le ?_
    rintro _ ⟨K, hK, rfl⟩ x hx
    exact e K hK x hx
  exact LinearMap.ext fun x => this (Submodule.mem_top (x := x))

theorem sum_projections_is_identity : ∑ I ∈ (atom_ideals_finite D).toFinset, killing_projection D I = LinearMap.id := by
  apply linear_map_eq_on_atoms
  intro K hK x hx
  rw [LinearMap.sum_apply, Finset.sum_eq_single K, killing_projection_id_on_ideal hx, LinearMap.id_apply]
  · intro I hI hIK
    exact killing_projection_zero_on_compl (distinct_atoms_orthogonal ((atom_ideals_finite D).mem_toFinset.1 hI) hK hIK hx)
  · intro h
    exact absurd ((atom_ideals_finite D).mem_toFinset.2 hK) h

theorem distinct_ideals_projections_orthogonal {I J : LieIdeal ℂ 𝕍} (hI : I ∈ atom_ideals D) (left_kernel_of_one_minus_eps : J ∈ atom_ideals D) (h : I ≠ J) :
    killing_projection D I ∘ₗ killing_projection D J = 0 :=
  LinearMap.ext fun x => killing_projection_zero_on_compl (distinct_atoms_orthogonal hI left_kernel_of_one_minus_eps h (killing_projection_mem_ideal J x))
end

section
variable {D : data_bundle_almost_complex_lattice_automorphic}
local notation "𝕍" => adjoint_module_type D.L
local notation "𝕛" => adjoint_module_linear_equiv D.L

theorem matrix_eq_of_vec_mul_eq_valuation_integrality_spectral {A B : sq_matrix D.n ℂ} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by simpa using h x)

theorem symm_j_bracket_as_ad (a : vec_2 D.n ℂ) (v : 𝕍) : (𝕛).symm ⁅𝕛 a, v⁆ = ad D.L ℂ a *ᵥ (𝕛).symm v := rfl

def ideal_to_matrix (I : LieIdeal ℂ 𝕍) : sq_matrix D.n ℂ :=
  LinearMap.toMatrix' ((𝕛).symm.toLinearMap ∘ₗ killing_projection D I ∘ₗ (𝕛).toLinearMap)

theorem ideal_to_matrix_vec_mul (I : LieIdeal ℂ 𝕍) (x : vec_2 D.n ℂ) : ideal_to_matrix I *ᵥ x = (𝕛).symm (killing_projection D I (𝕛 x)) := by
  rw [ideal_to_matrix, LinearMap.toMatrix'_mulVec]
  rfl

def dual_ideal_comap (I : LieIdeal ℂ 𝕍) : is_symplectic_form D.n ℂ := (I : Submodule ℂ 𝕍).comap (𝕛).toLinearMap

theorem mem_dual_ideal_comap_iff {I : LieIdeal ℂ 𝕍} {x : vec_2 D.n ℂ} : x ∈ dual_ideal_comap I ↔ 𝕛 x ∈ I := Iff.rfl

theorem ad_invariant_iff (W : is_symplectic_form D.n ℂ) : top_divides_y0 D.L W = ⊤ ↔ ∀ b ∈ W, ∀ x, ad D.L ℂ b *ᵥ x ∈ W := by
  rw [Submodule.eq_top_iff']
  simp only [top_divides_y0, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply]
  exact ⟨fun h b hb x => h x b hb, fun h x b hb => h b hb x⟩

theorem dual_ideal_comap_ad_invariant (I : LieIdeal ℂ 𝕍) : top_divides_y0 D.L (dual_ideal_comap I) = ⊤ := by
  rw [ad_invariant_iff]
  intro b hb x
  rw [mem_dual_ideal_comap_iff]
  show ⁅𝕛 b, 𝕛 x⁆ ∈ I
  rw [← lie_skew]
  exact I.neg_mem (I.lie_mem hb)

def ad_invariant_to_lie_ideal (W : is_symplectic_form D.n ℂ) (hW : top_divides_y0 D.L W = ⊤) : LieIdeal ℂ 𝕍 :=
  { (W.map (𝕛).toLinearMap) with
    lie_mem := fun {x m} hm => by
      obtain ⟨w, hw, rfl⟩ := hm
      refine ⟨ad D.L ℂ ((𝕛).symm x) *ᵥ w, ?_, rfl⟩
      rw [ad_antisymmetric_simultaneous_diagonalization_lie]
      exact W.neg_mem ((ad_invariant_iff W).1 hW w hw _) }

theorem mem_ad_invariant_to_lie_ideal_iff {W : is_symplectic_form D.n ℂ} {hW : top_divides_y0 D.L W = ⊤} {v : 𝕍} : v ∈ ad_invariant_to_lie_ideal W hW ↔ (𝕛).symm v ∈ W := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro h
    exact ⟨_, h, (𝕛).apply_symm_apply v⟩

theorem dual_ideal_comap_ad_invariant_to_lie_ideal (W : is_symplectic_form D.n ℂ) (hW : top_divides_y0 D.L W = ⊤) : dual_ideal_comap (ad_invariant_to_lie_ideal W hW) = W := by
  ext x
  rw [mem_dual_ideal_comap_iff, mem_ad_invariant_to_lie_ideal_iff, LinearEquiv.symm_apply_apply]

theorem dual_ideal_comap_eq_bot_iff {I : LieIdeal ℂ 𝕍} : dual_ideal_comap I = ⊥ ↔ I = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro v boolean_component_weight
    have : (𝕛).symm v ∈ dual_ideal_comap I := by rw [mem_dual_ideal_comap_iff, LinearEquiv.apply_symm_apply]; exact boolean_component_weight
    rw [h, Submodule.mem_bot] at this
    rw [LieSubmodule.mem_bot, ← (𝕛).apply_symm_apply v, this, map_zero]
  · rintro rfl
    ext x
    simp [mem_dual_ideal_comap_iff]

theorem dual_ideal_comap_le_iff {I J : LieIdeal ℂ 𝕍} : dual_ideal_comap I ≤ dual_ideal_comap J ↔ I ≤ J := by
  constructor
  · intro h v boolean_component_weight
    have := h (show (𝕛).symm v ∈ dual_ideal_comap I by rw [mem_dual_ideal_comap_iff, LinearEquiv.apply_symm_apply]; exact boolean_component_weight)
    rwa [mem_dual_ideal_comap_iff, LinearEquiv.apply_symm_apply] at this
  · intro h x hx
    exact h hx

theorem is_atom_iff_minimal_ad_invariant (I : LieIdeal ℂ 𝕍) : IsAtom I ↔ Minimal (fun W => W ≠ ⊥ ∧ top_divides_y0 D.L W = ⊤) (dual_ideal_comap I) := by
  constructor
  · intro hI
    refine ⟨⟨fun h => hI.1 (dual_ideal_comap_eq_bot_iff.1 h), dual_ideal_comap_ad_invariant I⟩, fun W hW hle => ?_⟩
    have left_kernel_of_one_minus_eps : ad_invariant_to_lie_ideal W hW.2 ≤ I := by rw [← dual_ideal_comap_le_iff, dual_ideal_comap_ad_invariant_to_lie_ideal]; exact hle
    rcases hI.le_iff.1 left_kernel_of_one_minus_eps with h | h
    · exact absurd (by rw [← dual_ideal_comap_ad_invariant_to_lie_ideal W hW.2, h, dual_ideal_comap_eq_bot_iff]) hW.1
    · rw [← h, dual_ideal_comap_ad_invariant_to_lie_ideal]
  · intro hm
    refine ⟨fun h => hm.1.1 (dual_ideal_comap_eq_bot_iff.2 h), fun J left_kernel_of_one_minus_eps => ?_⟩
    by_contra h
    have := hm.2 ⟨fun h' => h (dual_ideal_comap_eq_bot_iff.1 h'), dual_ideal_comap_ad_invariant J⟩ (dual_ideal_comap_le_iff.2 left_kernel_of_one_minus_eps.le)
    exact left_kernel_of_one_minus_eps.not_ge (dual_ideal_comap_le_iff.1 this)

theorem ideal_to_matrix_range_eq_dual_ideal_comap (I : LieIdeal ℂ 𝕍) : LinearMap.range (ideal_to_matrix I).mulVecLin = dual_ideal_comap I := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [Matrix.mulVecLin_apply, ideal_to_matrix_vec_mul, mem_dual_ideal_comap_iff, LinearEquiv.apply_symm_apply]
    exact killing_projection_mem_ideal I _
  · intro x hx
    refine ⟨x, ?_⟩
    rw [Matrix.mulVecLin_apply, ideal_to_matrix_vec_mul, killing_projection_id_on_ideal (x := 𝕛 x) hx, LinearEquiv.symm_apply_apply]

theorem primitive_idempotent_of_weight {I : LieIdeal ℂ 𝕍} (hI : I ∈ atom_ideals D) : unit_coefficient_in_valuation_ring D (ideal_to_matrix I) := by
  refine ⟨matrix_eq_of_vec_mul_eq_valuation_integrality_spectral fun x => ?_, fun a => matrix_eq_of_vec_mul_eq_valuation_integrality_spectral fun x => ?_, ?_⟩
  · rw [← mulVec_mulVec, ideal_to_matrix_vec_mul, ideal_to_matrix_vec_mul, LinearEquiv.apply_symm_apply, killing_projection_id_on_ideal (killing_projection_mem_ideal I _)]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, ideal_to_matrix_vec_mul, ideal_to_matrix_vec_mul, ← symm_j_bracket_as_ad]
    congr 1
    rw [← killing_projection_bracket_compat]
    rfl
  · rw [is_ad_invariant, ideal_to_matrix_range_eq_dual_ideal_comap]
    exact (is_atom_iff_minimal_ad_invariant I).1 hI
end

section
variable {D : data_bundle_almost_complex_lattice_automorphic}
local notation "𝕍" => adjoint_module_type D.L
local notation "𝕛" => adjoint_module_linear_equiv D.L

theorem weight_decomposition_exists {ε : sq_matrix D.n ℂ} (h : unit_coefficient_in_valuation_ring D ε) : ∃ I ∈ atom_ideals D, ε = ideal_to_matrix I := by
  obtain ⟨fiber_product_construction, hc, hm⟩ := h
  have hm' : Minimal (fun V => V ≠ ⊥ ∧ top_divides_y0 D.L V = ⊤) (LinearMap.range ε.mulVecLin) := hm
  have hW : top_divides_y0 D.L (LinearMap.range ε.mulVecLin) = ⊤ := hm'.1.2
  have hI : ad_invariant_to_lie_ideal _ hW ∈ atom_ideals D := (is_atom_iff_minimal_ad_invariant _).2 (by rw [dual_ideal_comap_ad_invariant_to_lie_ideal]; exact hm')
  refine ⟨_, hI, ?_⟩
  let f : 𝕍 →ₗ[ℂ] 𝕍 := (𝕛).toLinearMap ∘ₗ Matrix.toLin' ε ∘ₗ (𝕛).symm.toLinearMap
  have integrated_slice_measure : ∀ v, f v = 𝕛 (ε *ᵥ (𝕛).symm v) := fun v => rfl
  have fb : ∀ a v : 𝕍, f ⁅a, v⁆ = ⁅a, f v⁆ := by
    intro a v
    show 𝕛 (ε *ᵥ (ad D.L ℂ ((𝕛).symm a) *ᵥ (𝕛).symm v)) = 𝕛 (ad D.L ℂ ((𝕛).symm a) *ᵥ (ε *ᵥ (𝕛).symm v))
    rw [mulVec_mulVec, hc, ← mulVec_mulVec]
  have h_eq_8 : ∀ u v : 𝕍, f ⁅u, v⁆ = ⁅f u, v⁆ := by
    intro u v
    rw [← lie_skew, map_neg, fb, lie_skew]
  have h_infinite_place : ∀ v, f v ∈ ad_invariant_to_lie_ideal _ hW := fun v => by
    rw [mem_ad_invariant_to_lie_ideal_iff, integrated_slice_measure, LinearEquiv.symm_apply_apply]
    exact ⟨_, rfl⟩
  have d_dx2 : ∀ v, f (f v) = f v := fun v => by
    rw [integrated_slice_measure, integrated_slice_measure, LinearEquiv.symm_apply_apply, mulVec_mulVec, fiber_product_construction]
  have fix : ∀ v ∈ ad_invariant_to_lie_ideal _ hW, f v = v := by
    intro v boolean_component_weight
    rw [mem_ad_invariant_to_lie_ideal_iff] at boolean_component_weight
    obtain ⟨w, hw⟩ := boolean_component_weight
    have e1 : (𝕛).symm v = ε *ᵥ w := hw.symm
    rw [integrated_slice_measure, e1, mulVec_mulVec, fiber_product_construction, ← e1, LinearEquiv.apply_symm_apply]
  have key : f = killing_projection D (ad_invariant_to_lie_ideal _ hW) := by
    apply linear_map_eq_on_atoms
    intro K hK x hx
    by_cases hKI : K = ad_invariant_to_lie_ideal _ hW
    · subst hKI
      rw [fix x hx, killing_projection_id_on_ideal hx]
    · rw [killing_projection_zero_on_compl (distinct_atoms_orthogonal hI hK (Ne.symm hKI) hx)]
      apply faithful_bracket_implies_zero
      intro z
      have int_weight_to_lie : z = f z + (z - f z) := by abel
      rw [int_weight_to_lie, lie_add]
      have h1 : ⁅f x, f z⁆ = 0 := by
        rw [← h_eq_8]
        have m : ⁅x, f z⁆ ∈ K ⊓ ad_invariant_to_lie_ideal _ hW :=
          ⟨by rw [← lie_skew]; exact K.neg_mem (K.lie_mem hx), (ad_invariant_to_lie_ideal _ hW).lie_mem (h_infinite_place z)⟩
        rw [disjoint_iff.1 (IsAtom.disjoint_of_ne hK hI hKI)] at m
        rw [(LieSubmodule.mem_bot _).1 m, map_zero]
      have h2 : ⁅f x, z - f z⁆ = 0 := by
        rw [← h_eq_8, fb, map_sub, d_dx2, sub_self, lie_zero]
      rw [h1, h2, add_zero]
  apply matrix_eq_of_vec_mul_eq_valuation_integrality_spectral
  intro x
  rw [ideal_to_matrix_vec_mul, ← key, integrated_slice_measure, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

theorem weight_ideal_map_injective {I J : LieIdeal ℂ 𝕍} (h : ideal_to_matrix I = ideal_to_matrix J) : I = J := by
  have := congrArg (fun A : sq_matrix D.n ℂ => LinearMap.range A.mulVecLin) h
  simp only [ideal_to_matrix_range_eq_dual_ideal_comap] at this
  exact le_antisymm (dual_ideal_comap_le_iff.1 this.le) (dual_ideal_comap_le_iff.1 this.ge)

theorem sum_weights_equals_one : ∑ I ∈ (atom_ideals_finite D).toFinset, ideal_to_matrix I = 1 := by
  apply matrix_eq_of_vec_mul_eq_valuation_integrality_spectral
  intro x
  rw [← Matrix.toLin'_apply, map_sum, LinearMap.sum_apply]
  simp only [Matrix.toLin'_apply, ideal_to_matrix_vec_mul]
  rw [← map_sum, ← LinearMap.sum_apply, sum_projections_is_identity, LinearMap.id_apply, LinearEquiv.symm_apply_apply, one_mulVec]

theorem weights_orthogonal {I J : LieIdeal ℂ 𝕍} (hI : I ∈ atom_ideals D) (left_kernel_of_one_minus_eps : J ∈ atom_ideals D) (h : I ≠ J) :
    ideal_to_matrix I * ideal_to_matrix J = 0 := by
  apply matrix_eq_of_vec_mul_eq_valuation_integrality_spectral
  intro x
  rw [← mulVec_mulVec, ideal_to_matrix_vec_mul, ideal_to_matrix_vec_mul, LinearEquiv.apply_symm_apply, zero_mulVec]
  have := LinearMap.congr_fun (distinct_ideals_projections_orthogonal hI left_kernel_of_one_minus_eps h) (𝕛 x)
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at this
  rw [this, map_zero]
end

section
variable {D : data_bundle_almost_complex_lattice_automorphic}
local notation "𝕍" => adjoint_module_type D.L
local notation "𝕛" => adjoint_module_linear_equiv D.L

theorem ad_map_comm_ring_hom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : vec_2 D.n R) :
    (ad D.L R x).map φ = ad D.L S (fun i => φ (x i)) := by
  ext i j
  simp [ad, Matrix.sum_apply, map_sum, map_mul, Matrix.map_apply]

theorem weight_element_commutes_with_ad {ω : sq_matrix D.n ℚ} (hω : ω ∈ W.commutant_of_lie_element D) (a : vec_2 D.n ℂ) :
    matrix_determinant_diophantine_approximation.map_ofReal_formula ω * ad D.L ℂ a = ad D.L ℂ a * matrix_determinant_diophantine_approximation.map_ofReal_formula ω := by
  have hb : ∀ z : vec_2 D.n ℚ, matrix_determinant_diophantine_approximation.map_ofReal_formula ω * ad D.L ℂ (fun i => (z i : ℂ)) = ad D.L ℂ (fun i => (z i : ℂ)) * matrix_determinant_diophantine_approximation.map_ofReal_formula ω := by
    intro z
    have e : ad D.L ℂ (fun i => (z i : ℂ)) = (ad D.L ℚ z).map (Rat.castHom ℂ) := by rw [ad_map_comm_ring_hom]; rfl
    have em : matrix_determinant_diophantine_approximation.map_ofReal_formula ω = ω.map (Rat.castHom ℂ) := rfl
    rw [e, em, ← Matrix.map_mul, ← Matrix.map_mul, hω z]
  rw [pi_eq_sum_univ a]
  simp only [ad_eq_linear_map, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have := hb (fun j => if i = j then 1 else 0)
  simp only [apply_ite, Rat.cast_one, Rat.cast_zero, ad_eq_linear_map] at this
  exact this

def matrix_to_endomorphism_via_j (X : sq_matrix D.n ℂ) : 𝕍 →ₗ[ℂ] 𝕍 := (𝕛).toLinearMap ∘ₗ Matrix.toLin' X ∘ₗ (𝕛).symm.toLinearMap

theorem matrix_to_endomorphism_eval (X : sq_matrix D.n ℂ) (v : 𝕍) : matrix_to_endomorphism_via_j X v = 𝕛 (X *ᵥ (𝕛).symm v) := rfl

theorem commuting_matrix_preserves_bracket_right {X : sq_matrix D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) (a v : 𝕍) :
    matrix_to_endomorphism_via_j X ⁅a, v⁆ = ⁅a, matrix_to_endomorphism_via_j X v⁆ := by
  show 𝕛 (X *ᵥ (ad D.L ℂ ((𝕛).symm a) *ᵥ (𝕛).symm v)) = 𝕛 (ad D.L ℂ ((𝕛).symm a) *ᵥ (X *ᵥ (𝕛).symm v))
  rw [mulVec_mulVec, hX, ← mulVec_mulVec]

theorem commuting_matrix_preserves_bracket_left {X : sq_matrix D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) (u v : 𝕍) :
    matrix_to_endomorphism_via_j X ⁅u, v⁆ = ⁅matrix_to_endomorphism_via_j X u, v⁆ := by
  rw [← lie_skew, map_neg, commuting_matrix_preserves_bracket_right hX, lie_skew]

theorem centralizing_element_is_zero {K : LieIdeal ℂ 𝕍} {u : 𝕍} (h : ∀ w ∈ K, ⁅u, w⁆ = 0) : killing_projection D K u = 0 := by
  apply faithful_bracket_implies_zero
  intro z
  have int_weight_to_lie : z = killing_projection D K z + (z - killing_projection D K z) := by abel
  rw [int_weight_to_lie, lie_add]
  have h1 : ⁅killing_projection D K u, killing_projection D K z⁆ = 0 := by
    have exists_derivative_operator : killing_projection D K u = u - (u - killing_projection D K u) := by abel
    rw [exists_derivative_operator, sub_lie, h _ (killing_projection_mem_ideal K z)]
    have m : ⁅u - killing_projection D K u, killing_projection D K z⁆ ∈ K ⊓ K.killingCompl :=
      ⟨K.lie_mem (killing_projection_mem_ideal K z), by rw [← lie_skew]; exact K.killingCompl.neg_mem (K.killingCompl.lie_mem (killing_projection_residual_in_compl K u))⟩
    rw [disjoint_iff.1 K.isCompl_killingCompl.disjoint] at m
    rw [(LieSubmodule.mem_bot _).1 m, sub_zero]
  have h2 : ⁅killing_projection D K u, z - killing_projection D K z⁆ = 0 := by
    have m : ⁅killing_projection D K u, z - killing_projection D K z⁆ ∈ K ⊓ K.killingCompl :=
      ⟨by rw [← lie_skew]; exact K.neg_mem (K.lie_mem (killing_projection_mem_ideal K u)), K.killingCompl.lie_mem (killing_projection_residual_in_compl K z)⟩
    rw [disjoint_iff.1 K.isCompl_killingCompl.disjoint] at m
    exact (LieSubmodule.mem_bot _).1 m
  rw [h1, h2, add_zero]

theorem commuting_matrix_preserves_weight_ideal {X : sq_matrix D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) {I : LieIdeal ℂ 𝕍} (hI : I ∈ atom_ideals D)
    {x : 𝕍} (hx : x ∈ I) : matrix_to_endomorphism_via_j X x ∈ I := by
  have e : matrix_to_endomorphism_via_j X x = ∑ K ∈ (atom_ideals_finite D).toFinset, killing_projection D K (matrix_to_endomorphism_via_j X x) := by
    rw [← LinearMap.sum_apply, sum_projections_is_identity, LinearMap.id_apply]
  rw [e, Finset.sum_eq_single I]
  · exact killing_projection_mem_ideal I _
  · intro K hK hKI
    apply centralizing_element_is_zero
    intro w hw
    rw [← commuting_matrix_preserves_bracket_left hX]
    have m : ⁅x, w⁆ ∈ I ⊓ K := ⟨by rw [← lie_skew]; exact I.neg_mem (I.lie_mem hx), K.lie_mem hw⟩
    rw [disjoint_iff.1 (IsAtom.disjoint_of_ne hI ((atom_ideals_finite D).mem_toFinset.1 hK) (Ne.symm hKI))] at m
    rw [(LieSubmodule.mem_bot _).1 m, map_zero]
  · intro h
    exact absurd ((atom_ideals_finite D).mem_toFinset.2 hI) h

theorem commuting_matrix_scalar_on_weight_ideal {X : sq_matrix D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) {I : LieIdeal ℂ 𝕍}
    (hI : I ∈ atom_ideals D) : ∃ c : ℂ, ∀ x ∈ I, matrix_to_endomorphism_via_j X x = c • x := by
  have hinv : ∀ x ∈ LieSubmodule.toSubmodule I, matrix_to_endomorphism_via_j X x ∈ LieSubmodule.toSubmodule I := fun x hx => commuting_matrix_preserves_weight_ideal hX hI hx
  have hnt : Nontrivial (LieSubmodule.toSubmodule I) := by
    rw [Submodule.nontrivial_iff_ne_bot, ne_eq, LieSubmodule.toSubmodule_eq_bot]
    exact hI.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((matrix_to_endomorphism_via_j X).restrict hinv)
  obtain ⟨v, boolean_component_weight⟩ := hc.exists_hasEigenvector
  let E : LieIdeal ℂ 𝕍 :=
    { toSubmodule := LieSubmodule.toSubmodule I ⊓ LinearMap.ker (matrix_to_endomorphism_via_j X - c • LinearMap.id)
      lie_mem := fun {a m} hm => by
        obtain ⟨h1, h2⟩ := hm
        refine ⟨I.lie_mem h1, ?_⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero] at h2 ⊢
        rw [commuting_matrix_preserves_bracket_right hX, h2, lie_smul] }
  have hE : E ≤ I := fun x hx => hx.1
  have h_e_eq_zero : E ≠ ⊥ := by
    intro h
    have hm : (v : 𝕍) ∈ E := by
      refine ⟨v.2, ?_⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero]
      exact congrArg Subtype.val boolean_component_weight.apply_eq_smul
    rw [h, LieSubmodule.mem_bot] at hm
    exact boolean_component_weight.2 (Subtype.ext hm)
  have aux_hypothesis : E = I := (hI.le_iff.1 hE).resolve_left h_e_eq_zero
  refine ⟨c, fun x hx => ?_⟩
  have : x ∈ E := aux_hypothesis ▸ hx
  have h2 := this.2
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at h2
  exact h2
end

section
variable {D : data_bundle_almost_complex_lattice_automorphic}
local notation "𝕍" => adjoint_module_type D.L
local notation "𝕛" => adjoint_module_linear_equiv D.L

def is_scalar_on_ideal (I : LieIdeal ℂ 𝕍) (X : sq_matrix D.n ℂ) (c : ℂ) : Prop := ∀ x ∈ dual_ideal_comap I, X *ᵥ x = c • x

theorem exists_scalar_on_weight_ideal {X : sq_matrix D.n ℂ} (hX : ∀ a, X * ad D.L ℂ a = ad D.L ℂ a * X) {I : LieIdeal ℂ 𝕍}
    (hI : I ∈ atom_ideals D) : ∃ c, is_scalar_on_ideal I X c := by
  obtain ⟨c, hc⟩ := commuting_matrix_scalar_on_weight_ideal hX hI
  refine ⟨c, fun x hx => ?_⟩
  have h1 := congrArg (𝕛).symm (hc _ (mem_dual_ideal_comap_iff.1 hx))
  rw [matrix_to_endomorphism_eval, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, map_smul,
    LinearEquiv.symm_apply_apply] at h1
  exact h1

theorem matrix_eq_of_eigenvector_agreement {X Y : sq_matrix D.n ℂ} (h : ∀ K ∈ atom_ideals D, ∀ x ∈ dual_ideal_comap K, X *ᵥ x = Y *ᵥ x) : X = Y := by
  have e : matrix_to_endomorphism_via_j X = matrix_to_endomorphism_via_j Y := linear_map_eq_on_atoms fun K hK v boolean_component_weight => by
    rw [matrix_to_endomorphism_eval, matrix_to_endomorphism_eval, h K hK _ (by rw [mem_dual_ideal_comap_iff, LinearEquiv.apply_symm_apply]; exact boolean_component_weight)]
  apply matrix_eq_of_vec_mul_eq_valuation_integrality_spectral
  intro x
  have := LinearMap.congr_fun e (𝕛 x)
  rw [matrix_to_endomorphism_eval, matrix_to_endomorphism_eval, LinearEquiv.symm_apply_apply] at this
  exact (𝕛).injective this

theorem eigenvalue_of_identity_on_ideal (I : LieIdeal ℂ 𝕍) : is_scalar_on_ideal I (ideal_to_matrix I) 1 := fun x hx => by
  rw [ideal_to_matrix_vec_mul, killing_projection_id_on_ideal (x := 𝕛 x) hx, LinearEquiv.symm_apply_apply, one_smul]

theorem eigenvalue_zero_for_distinct_ideal {I K : LieIdeal ℂ 𝕍} (hI : I ∈ atom_ideals D) (hK : K ∈ atom_ideals D) (h : K ≠ I) : is_scalar_on_ideal K (ideal_to_matrix I) 0 :=
  fun x hx => by
    rw [ideal_to_matrix_vec_mul, killing_projection_zero_on_compl (distinct_atoms_orthogonal hI hK (Ne.symm h) (mem_dual_ideal_comap_iff.1 hx)), map_zero, zero_smul]

theorem matrix_sum_mul_vec_distributes {ι : Type} (s : Finset ι) (A : ι → sq_matrix D.n ℂ) (x : vec_2 D.n ℂ) :
    (∑ i ∈ s, A i) *ᵥ x = ∑ i ∈ s, A i *ᵥ x := by
  rw [← Matrix.toLin'_apply, map_sum, LinearMap.sum_apply]
  rfl

theorem rational_element_in_span_of_eigenvectors {ω : sq_matrix D.n ℚ} (hω : ω ∈ W.commutant_of_lie_element D) :
    matrix_determinant_diophantine_approximation.map_ofReal_formula ω ∈ Submodule.span ℂ (((atom_ideals_finite D).toFinset.image ideal_to_matrix : Finset (sq_matrix D.n ℂ)) : Set (sq_matrix D.n ℂ)) := by
  classical
  have hX := weight_element_commutes_with_ad hω
  have ex : ∀ I : LieIdeal ℂ 𝕍, ∃ c, I ∈ atom_ideals D → is_scalar_on_ideal I (matrix_determinant_diophantine_approximation.map_ofReal_formula ω) c := by
    intro I
    by_cases hI : I ∈ atom_ideals D
    · obtain ⟨c, hc⟩ := exists_scalar_on_weight_ideal hX hI
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hI⟩
  choose c hc using ex
  have e : matrix_determinant_diophantine_approximation.map_ofReal_formula ω = ∑ I ∈ (atom_ideals_finite D).toFinset, c I • ideal_to_matrix I := by
    apply matrix_eq_of_eigenvector_agreement
    intro K hK x hx
    rw [matrix_sum_mul_vec_distributes, hc K hK x hx, Finset.sum_eq_single K]
    · rw [smul_mulVec, eigenvalue_of_identity_on_ideal K x hx, one_smul]
    · intro I hI hIK
      rw [smul_mulVec, eigenvalue_zero_for_distinct_ideal ((atom_ideals_finite D).mem_toFinset.1 hI) hK (Ne.symm hIK) x hx, zero_smul, smul_zero]
    · intro h
      exact absurd ((atom_ideals_finite D).mem_toFinset.2 hK) h
  rw [e]
  refine Submodule.sum_mem _ fun I hI => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rw [Finset.coe_image]
  exact ⟨I, hI, rfl⟩

theorem commuting_element_in_eigenspace_span {X : sq_matrix D.n ℂ}
    (hX : ∀ z : vec_2 D.n ℚ, X * (ad D.L ℚ z).map (Rat.castHom ℂ) = (ad D.L ℚ z).map (Rat.castHom ℂ) * X) :
    X ∈ Submodule.span ℂ (matrix_determinant_diophantine_approximation.map_ofReal_formula '' W.commutant_of_lie_element D) := by
  classical
  let b := Basis.ofVectorSpace ℚ ℂ
  let valuation_embedding_lifting : Basis.ofVectorSpaceIndex ℚ ℂ → sq_matrix D.n ℚ := fun α => Matrix.of fun i j => b.repr (X i j) α
  let S := Finset.univ.biUnion (fun p : Fin D.n × Fin D.n => (b.repr (X p.1 p.2)).support)
  have hS : ∀ i j, (b.repr (X i j)).support ⊆ S := fun i j =>
    Finset.subset_biUnion_of_mem (fun p : Fin D.n × Fin D.n => (b.repr (X p.1 p.2)).support) (Finset.mem_univ (i, j))
  have hXe : X = ∑ α ∈ S, b α • matrix_determinant_diophantine_approximation.map_ofReal_formula (valuation_embedding_lifting α) := by
    ext i j
    rw [Matrix.sum_apply]
    conv_lhs => rw [← b.linearCombination_repr (X i j)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (hS i j)]
    · refine Finset.sum_congr rfl fun α _ => ?_
      simp only [Matrix.smul_apply, matrix_determinant_diophantine_approximation.map_ofReal_formula, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, valuation_embedding_lifting, Rat.smul_def]
      ring
    · intro α _
      exact zero_smul _ _
  rw [hXe]
  refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨valuation_embedding_lifting α, ?_, rfl⟩)
  intro z
  ext i j
  have h1 := congrArg (fun M : sq_matrix D.n ℂ => b.repr (M i j) α) (hX z)
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply] at h1
  simp only [Matrix.mul_apply, Matrix.of_apply, valuation_embedding_lifting]
  have r1 : ∀ (q : ℚ) (w : ℂ), b.repr (w * Rat.castHom ℂ q) α = q * b.repr w α := fun q w => by
    rw [Rat.coe_castHom, mul_comm, ← Rat.smul_def, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  have r2 : ∀ (q : ℚ) (w : ℂ), b.repr (Rat.castHom ℂ q * w) α = q * b.repr w α := fun q w => by
    rw [Rat.coe_castHom, ← Rat.smul_def, LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  simp only [r1, r2] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _
end

section
variable {D : data_bundle_almost_complex_lattice_automorphic}
local notation "𝕍" => adjoint_module_type D.L
local notation "𝕛" => adjoint_module_linear_equiv D.L
local notation "𝔽" => algebraicClosure ℚ ℂ

theorem ideal_eigenvector_in_weight_span {I : LieIdeal ℂ 𝕍} (hI : I ∈ atom_ideals D) : ideal_to_matrix I ∈ Submodule.span ℂ (matrix_determinant_diophantine_approximation.map_ofReal_formula '' W.commutant_of_lie_element D) := by
  apply commuting_element_in_eigenspace_span
  intro z
  rw [ad_map_comm_ring_hom]
  exact (primitive_idempotent_of_weight hI).2.1 _

theorem eigenvalue_additive {I : LieIdeal ℂ 𝕍} {X Y : sq_matrix D.n ℂ} {c d : ℂ} (h : is_scalar_on_ideal I X c) (h' : is_scalar_on_ideal I Y d) :
    is_scalar_on_ideal I (X + Y) (c + d) := fun x hx => by rw [add_mulVec, h x hx, h' x hx, add_smul]

theorem eigenvalue_scalar_mul {I : LieIdeal ℂ 𝕍} {X : sq_matrix D.n ℂ} {c : ℂ} (a : ℂ) (h : is_scalar_on_ideal I X c) :
    is_scalar_on_ideal I (a • X) (a * c) := fun x hx => by rw [smul_mulVec, h x hx, smul_smul]

theorem eigenvalue_multiplicative {I : LieIdeal ℂ 𝕍} {X Y : sq_matrix D.n ℂ} {c d : ℂ} (h : is_scalar_on_ideal I X c) (h' : is_scalar_on_ideal I Y d) :
    is_scalar_on_ideal I (X * Y) (c * d) := fun x hx => by
  rw [← mulVec_mulVec, h' x hx, mulVec_smul, h x hx, smul_smul, mul_comm]

theorem identity_eigenvalue_one (I : LieIdeal ℂ 𝕍) : is_scalar_on_ideal I 1 1 := fun x _ => by rw [one_mulVec, one_smul]

theorem zero_eigenvalue_zero (I : LieIdeal ℂ 𝕍) : is_scalar_on_ideal I 0 0 := fun x _ => by rw [zero_mulVec, zero_smul]

theorem eigenvalue_eq_subst {I : LieIdeal ℂ 𝕍} {X : sq_matrix D.n ℂ} {c c' : ℂ} (h : is_scalar_on_ideal I X c) (e : c = c') : is_scalar_on_ideal I X c' :=
  e ▸ h

theorem distinguished_ideal_has_nonzero_eigenvector {I : LieIdeal ℂ 𝕍} (hI : I ∈ atom_ideals D) : ∃ x ∈ dual_ideal_comap I, x ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot fun h => hI.1 (dual_ideal_comap_eq_bot_iff.1 h)

theorem eigenvalue_unique_for_distinguished_ideal {I : LieIdeal ℂ 𝕍} {X : sq_matrix D.n ℂ} {c c' : ℂ} (hI : I ∈ atom_ideals D) (h : is_scalar_on_ideal I X c)
    (h' : is_scalar_on_ideal I X c') : c = c' := by
  obtain ⟨x, hx, x0⟩ := distinguished_ideal_has_nonzero_eigenvector hI
  exact smul_left_injective ℂ x0 ((h x hx).symm.trans (h' x hx))

theorem aeval_preserves_eigenvector_valuation_integrality_spectral {A : sq_matrix D.n ℂ} {x : vec_2 D.n ℂ} {c : ℂ} (h : A *ᵥ x = c • x) (p : Polynomial ℚ) :
    Polynomial.aeval A p *ᵥ x = Polynomial.aeval c p • x := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun k a hk => ?_)
  · rw [Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, one_mulVec,
      algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, hp, hq, add_smul]
  · have e1 : Polynomial.C a * Polynomial.X ^ (k + 1) = (Polynomial.C a * Polynomial.X ^ k) * Polynomial.X := by
      rw [pow_succ, mul_assoc]
    rw [e1, map_mul (Polynomial.aeval A), map_mul (Polynomial.aeval c), Polynomial.aeval_X, Polynomial.aeval_X,
      ← mulVec_mulVec, h, mulVec_smul, hk, smul_smul, mul_comm]

theorem eigenvalue_is_algebraic {ω : sq_matrix D.n ℚ} {I : LieIdeal ℂ 𝕍} (hI : I ∈ atom_ideals D) {c : ℂ} (h : is_scalar_on_ideal I (matrix_determinant_diophantine_approximation.map_ofReal_formula ω) c) :
    IsAlgebraic ℚ c := by
  obtain ⟨x, hx, x0⟩ := distinguished_ideal_has_nonzero_eigenvector hI
  have hcp : Polynomial.aeval (matrix_determinant_diophantine_approximation.map_ofReal_formula ω) ω.charpoly = 0 := by
    have e : matrix_determinant_diophantine_approximation.map_ofReal_formula ω = (Algebra.ofId ℚ ℂ).mapMatrix ω := rfl
    rw [e, Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
  refine ⟨ω.charpoly, (Matrix.charpoly_monic ω).ne_zero, ?_⟩
  have := aeval_preserves_eigenvector_valuation_integrality_spectral (h x hx) ω.charpoly
  rw [hcp, zero_mulVec] at this
  exact (smul_eq_zero.1 this.symm).resolve_right x0

def matrix_has_rational_entries (X : sq_matrix D.n ℂ) : Prop := ∀ i j, X i j ∈ 𝔽

theorem rational_entries_mul {X Y : sq_matrix D.n ℂ} (hX : matrix_has_rational_entries X) (hY : matrix_has_rational_entries Y) : matrix_has_rational_entries (X * Y) := fun i j => by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hX i k) (hY k j)

theorem rational_entries_add {X Y : sq_matrix D.n ℂ} (hX : matrix_has_rational_entries X) (hY : matrix_has_rational_entries Y) : matrix_has_rational_entries (X + Y) := fun i j => by
  rw [Matrix.add_apply]
  exact add_mem (hX i j) (hY i j)

theorem rational_entries_smul {X : sq_matrix D.n ℂ} {c : ℂ} (hc : c ∈ 𝔽) (hX : matrix_has_rational_entries X) : matrix_has_rational_entries (c • X) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_mem hc (hX i j)

theorem identity_has_rational_entries : matrix_has_rational_entries (1 : sq_matrix D.n ℂ) := fun i j => by
  rw [one_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem image_of_rational_matrix_has_rational_entries (ω : sq_matrix D.n ℚ) : matrix_has_rational_entries (matrix_determinant_diophantine_approximation.map_ofReal_formula ω) := fun i j => by
  show ((ω i j : ℚ) : ℂ) ∈ 𝔽
  rw [← eq_ratCast (algebraMap ℚ ℂ)]
  exact (algebraicClosure ℚ ℂ).algebraMap_mem _

theorem distinct_ideals_distinguish_eigenvalues {I J : LieIdeal ℂ 𝕍} (hI : I ∈ atom_ideals D) (left_kernel_of_one_minus_eps : J ∈ atom_ideals D) (h : I ≠ J) :
    ∃ ω ∈ W.commutant_of_lie_element D, ∃ c d, is_scalar_on_ideal I (matrix_determinant_diophantine_approximation.map_ofReal_formula ω) c ∧ is_scalar_on_ideal J (matrix_determinant_diophantine_approximation.map_ofReal_formula ω) d ∧ c ≠ d := by
  by_contra hcon
  push Not at hcon
  have key : ∀ X ∈ Submodule.span ℂ (matrix_determinant_diophantine_approximation.map_ofReal_formula '' W.commutant_of_lie_element D), ∃ c, is_scalar_on_ideal I X c ∧ is_scalar_on_ideal J X c := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ω, hω, rfl⟩ := hx
      obtain ⟨c, hc⟩ := exists_scalar_on_weight_ideal (weight_element_commutes_with_ad hω) hI
      obtain ⟨d, hd⟩ := exists_scalar_on_weight_ideal (weight_element_commutes_with_ad hω) left_kernel_of_one_minus_eps
      exact ⟨c, hc, eigenvalue_eq_subst hd (hcon ω hω c d hc hd).symm⟩
    | zero => exact ⟨0, zero_eigenvalue_zero I, zero_eigenvalue_zero J⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, h1, h2⟩ := hx
      obtain ⟨d, h3, h4⟩ := hy
      exact ⟨c + d, eigenvalue_additive h1 h3, eigenvalue_additive h2 h4⟩
    | smul a x _ hx =>
      obtain ⟨c, h1, h2⟩ := hx
      exact ⟨a * c, eigenvalue_scalar_mul a h1, eigenvalue_scalar_mul a h2⟩
  obtain ⟨c, h1, h2⟩ := key _ (ideal_eigenvector_in_weight_span hI)
  have e1 := eigenvalue_unique_for_distinguished_ideal hI h1 (eigenvalue_of_identity_on_ideal I)
  have e2 := eigenvalue_unique_for_distinguished_ideal left_kernel_of_one_minus_eps h2 (eigenvalue_zero_for_distinct_ideal hI left_kernel_of_one_minus_eps (Ne.symm h))
  exact one_ne_zero (e1.symm.trans e2)

theorem eigenvalue_prod_of_list {K : LieIdeal ℂ 𝕍} (l : List (sq_matrix D.n ℂ)) (h : ∀ X ∈ l, ∃ c, is_scalar_on_ideal K X c) :
    ∃ c, is_scalar_on_ideal K l.prod c := by
  induction l with
  | nil => exact ⟨1, identity_eigenvalue_one K⟩
  | cons X l ih =>
    obtain ⟨c, hc⟩ := h X (List.mem_cons_self ..)
    obtain ⟨d, hd⟩ := ih fun Y hY => h Y (List.mem_cons_of_mem _ hY)
    rw [List.prod_cons]
    exact ⟨c * d, eigenvalue_multiplicative hc hd⟩

theorem eigenvalue_one_prod_of_list {K : LieIdeal ℂ 𝕍} (l : List (sq_matrix D.n ℂ)) (h : ∀ X ∈ l, is_scalar_on_ideal K X 1) : is_scalar_on_ideal K l.prod 1 := by
  induction l with
  | nil => exact identity_eigenvalue_one K
  | cons X l ih =>
    rw [List.prod_cons]
    exact eigenvalue_eq_subst (eigenvalue_multiplicative (h X (List.mem_cons_self ..)) (ih fun Y hY => h Y (List.mem_cons_of_mem _ hY)))
      (mul_one 1)

theorem eigenvalue_zero_prod_of_list {K : LieIdeal ℂ 𝕍} (l : List (sq_matrix D.n ℂ)) (h : ∀ X ∈ l, ∃ c, is_scalar_on_ideal K X c)
    (h0 : ∃ X ∈ l, is_scalar_on_ideal K X 0) : is_scalar_on_ideal K l.prod 0 := by
  induction l with
  | nil =>
    obtain ⟨X, hX, -⟩ := h0
    simp at hX
  | cons X l ih =>
    rw [List.prod_cons]
    obtain ⟨Y, hY, log_height_nonneg_2⟩ := h0
    rcases List.mem_cons.1 hY with rfl | hY'
    · obtain ⟨d, hd⟩ := eigenvalue_prod_of_list l fun Z one_point_weighted_sum_probabilistic_independence_bounds => h Z (List.mem_cons_of_mem _ one_point_weighted_sum_probabilistic_independence_bounds)
      exact eigenvalue_eq_subst (eigenvalue_multiplicative log_height_nonneg_2 hd) (zero_mul d)
    · obtain ⟨c, hc⟩ := h X (List.mem_cons_self ..)
      exact eigenvalue_eq_subst (eigenvalue_multiplicative hc (ih (fun Z one_point_weighted_sum_probabilistic_independence_bounds => h Z (List.mem_cons_of_mem _ one_point_weighted_sum_probabilistic_independence_bounds)) ⟨Y, hY', log_height_nonneg_2⟩)) (mul_zero c)

theorem rational_entries_prod_of_list (l : List (sq_matrix D.n ℂ)) (h : ∀ X ∈ l, matrix_has_rational_entries X) : matrix_has_rational_entries l.prod := by
  induction l with
  | nil => exact identity_has_rational_entries
  | cons X l ih =>
    rw [List.prod_cons]
    exact rational_entries_mul (h X (List.mem_cons_self ..)) (ih fun Y hY => h Y (List.mem_cons_of_mem _ hY))

theorem matrix_coefficients_algebraic {I : LieIdeal ℂ 𝕍} (hI : I ∈ atom_ideals D) : ∀ i j, IsAlgebraic ℚ (ideal_to_matrix I i j) := by
  classical
  have ex : ∀ J : LieIdeal ℂ 𝕍, ∃ e : sq_matrix D.n ℂ, J ∈ atom_ideals D → J ≠ I →
      is_scalar_on_ideal I e 1 ∧ is_scalar_on_ideal J e 0 ∧ (∀ K ∈ atom_ideals D, ∃ c, is_scalar_on_ideal K e c) ∧ matrix_has_rational_entries e := by
    intro J
    by_cases left_kernel_of_one_minus_eps : J ∈ atom_ideals D ∧ J ≠ I
    · obtain ⟨ω, hω, c, d, hc, hd, hcd⟩ := distinct_ideals_distinguish_eigenvalues hI left_kernel_of_one_minus_eps.1 (Ne.symm left_kernel_of_one_minus_eps.2)
      have cd : c - d ≠ 0 := sub_ne_zero.2 hcd
      have mk : ∀ K, ∀ c', is_scalar_on_ideal K (matrix_determinant_diophantine_approximation.map_ofReal_formula ω) c' →
          is_scalar_on_ideal K ((c - d)⁻¹ • (matrix_determinant_diophantine_approximation.map_ofReal_formula ω + (-d) • 1)) ((c - d)⁻¹ * (c' + -d * 1)) :=
        fun K c' h' => eigenvalue_scalar_mul _ (eigenvalue_additive h' (eigenvalue_scalar_mul (-d) (identity_eigenvalue_one K)))
      refine ⟨(c - d)⁻¹ • (matrix_determinant_diophantine_approximation.map_ofReal_formula ω + (-d) • 1), fun _ _ => ⟨?_, ?_, ?_, ?_⟩⟩
      · exact eigenvalue_eq_subst (mk I c hc) (by rw [mul_one, ← sub_eq_add_neg, inv_mul_cancel₀ cd])
      · exact eigenvalue_eq_subst (mk J d hd) (by rw [mul_one, add_neg_cancel, mul_zero])
      · intro K hK
        obtain ⟨c', hc'⟩ := exists_scalar_on_weight_ideal (weight_element_commutes_with_ad hω) hK
        exact ⟨_, mk K c' hc'⟩
      · have ac : c ∈ 𝔽 := mem_algebraicClosure_iff.2 (eigenvalue_is_algebraic hI hc)
        have mem_A_j_div_mem_A_j : d ∈ 𝔽 := mem_algebraicClosure_iff.2 (eigenvalue_is_algebraic left_kernel_of_one_minus_eps.1 hd)
        exact rational_entries_smul (inv_mem (sub_mem ac mem_A_j_div_mem_A_j)) (rational_entries_add (image_of_rational_matrix_has_rational_entries ω) (rational_entries_smul (neg_mem mem_A_j_div_mem_A_j) identity_has_rational_entries))
    · exact ⟨1, fun h1 h2 => absurd ⟨h1, h2⟩ left_kernel_of_one_minus_eps⟩
  choose e he using ex
  have vec_mem_adjoin_range : ∀ X ∈ ((atom_ideals_finite D).toFinset.erase I).toList.map e, ∃ J, J ∈ atom_ideals D ∧ J ≠ I ∧ e J = X := by
    intro X hX
    obtain ⟨J, left_kernel_of_one_minus_eps, rfl⟩ := List.mem_map.1 hX
    rw [Finset.mem_toList, Finset.mem_erase] at left_kernel_of_one_minus_eps
    exact ⟨J, (atom_ideals_finite D).mem_toFinset.1 left_kernel_of_one_minus_eps.2, left_kernel_of_one_minus_eps.1, rfl⟩
  have hP : ideal_to_matrix I = (((atom_ideals_finite D).toFinset.erase I).toList.map e).prod := by
    apply matrix_eq_of_eigenvector_agreement
    intro K hK x hx
    by_cases hKI : K = I
    · subst hKI
      rw [eigenvalue_of_identity_on_ideal K x hx]
      refine ((eigenvalue_one_prod_of_list _ fun X hX => ?_) x hx).symm
      obtain ⟨J, left_kernel_of_one_minus_eps, hJI, rfl⟩ := vec_mem_adjoin_range X hX
      exact (he J left_kernel_of_one_minus_eps hJI).1
    · rw [eigenvalue_zero_for_distinct_ideal hI hK hKI x hx]
      refine ((eigenvalue_zero_prod_of_list _ (fun X hX => ?_) ⟨e K, ?_, (he K hK hKI).2.1⟩) x hx).symm
      · obtain ⟨J, left_kernel_of_one_minus_eps, hJI, rfl⟩ := vec_mem_adjoin_range X hX
        exact (he J left_kernel_of_one_minus_eps hJI).2.2.1 K hK
      · refine List.mem_map_of_mem ?_
        rw [Finset.mem_toList, Finset.mem_erase]
        exact ⟨hKI, (atom_ideals_finite D).mem_toFinset.2 hK⟩
  have hF : matrix_has_rational_entries (ideal_to_matrix I) := by
    rw [hP]
    refine rational_entries_prod_of_list _ fun X hX => ?_
    obtain ⟨J, left_kernel_of_one_minus_eps, hJI, rfl⟩ := vec_mem_adjoin_range X hX
    exact (he J left_kernel_of_one_minus_eps hJI).2.2.2
  exact fun i j => mem_algebraicClosure_iff.1 (hF i j)
end

theorem centralizer_idempotent_decomposition_result : centralizer_and_idempotent_decomposition := by
  intro D
  refine ⟨fun 𝔱 δ hc hδ hf ω hω => cartan_elem_commutes_with_weight D 𝔱 δ hc hδ hf ω hω, (atom_ideals_finite D).toFinset.image ideal_to_matrix, ?_, ?_, ?_, ?_⟩
  · intro ε
    rw [Finset.mem_image]
    constructor
    · rintro ⟨I, hI, rfl⟩
      exact primitive_idempotent_of_weight ((atom_ideals_finite D).mem_toFinset.1 hI)
    · intro h
      obtain ⟨I, hI, rfl⟩ := weight_decomposition_exists h
      exact ⟨I, (atom_ideals_finite D).mem_toFinset.2 hI, rfl⟩
  · rw [Finset.sum_image fun I _ J _ h => weight_ideal_map_injective h]
    exact sum_weights_equals_one
  · apply le_antisymm
    · rw [Submodule.span_le]
      intro ε hε
      rw [Finset.coe_image] at hε
      obtain ⟨I, hI, rfl⟩ := hε
      exact ideal_eigenvector_in_weight_span ((atom_ideals_finite D).mem_toFinset.1 hI)
    · rw [Submodule.span_le]
      rintro _ ⟨ω, hω, rfl⟩
      exact rational_element_in_span_of_eigenvectors hω
  · intro ε hε
    rw [Finset.mem_image] at hε
    obtain ⟨I, hI, rfl⟩ := hε
    refine ⟨matrix_coefficients_algebraic ((atom_ideals_finite D).mem_toFinset.1 hI), fun ε' hε' kernel_nonzero => ?_⟩
    rw [Finset.mem_image] at hε'
    obtain ⟨J, left_kernel_of_one_minus_eps, rfl⟩ := hε'
    exact weights_orthogonal ((atom_ideals_finite D).mem_toFinset.1 hI) ((atom_ideals_finite D).mem_toFinset.1 left_kernel_of_one_minus_eps) fun h => kernel_nonzero (h ▸ rfl)

end almost_complex_lattice_automorphic.valuation_integrality_spectral
