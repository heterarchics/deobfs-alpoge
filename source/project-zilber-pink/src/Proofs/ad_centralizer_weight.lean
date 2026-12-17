import Mathlib
import Proofs.gl_modular_reduction

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix
open E (vector_field_and_frame_conditions)

section section_name_50
variable {n n₁ : ℕ}

theorem ad_single_basis (L : structure_alt_jac n) (R : Type) [CommRing R] (i : Fin n) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  simp [ad, Pi.single_apply]

theorem centralizer_commute_iff_weight_decomposition_proximity (L : structure_alt_jac n) {R : Type} [Field R] {T : sq_matrix n R} :
    T ∈ exists_commute L R ↔ ∀ i, T * (L.c i).map (Int.cast : ℤ → R) = (L.c i).map (Int.cast : ℤ → R) * T := by
  constructor
  · intro h i
    have h' : ∀ x, T * ad L R x = ad L R x * T := h
    have := h' (Pi.single i 1)
    rwa [ad_single_basis] at this
  · intro h
    show ∀ x, T * ad L R x = ad L R x * T
    intro x
    simp only [ad, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]

theorem ad_module_action (L : structure_alt_jac n) {R : Type} [Field R] {T : sq_matrix n R} (hT : T ∈ exists_commute L R) (x : vec_2 n R) :
    ad L R (T *ᵥ x) = T * ad L R x := by
  have hT' : ∀ y, T * ad L R y = ad L R y * T := hT
  refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
  simp only [Matrix.toLin'_apply]
  calc ad L R (T *ᵥ x) *ᵥ y = -(ad L R y *ᵥ (T *ᵥ x)) := almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie _ _
    _ = -((ad L R y * T) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = -((T * ad L R y) *ᵥ x) := by rw [hT' y]
    _ = -(T *ᵥ (ad L R y *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
    _ = -(T *ᵥ (-(ad L R x *ᵥ y))) := by rw [almost_complex_lattice_automorphic.L.ad_antisymmetric_simultaneous_diagonalization_lie y x]
    _ = (T * ad L R x) *ᵥ y := by rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec]

theorem centralizer_commutative_weight_decomposition_proximity {L : structure_alt_jac n} {J₀ : vec_2 n ℝ} (h : J₀ ∈ special_mu_set L) {R : Type} [Field R] [CharZero R]
    {T S : sq_matrix n R} (hT : T ∈ exists_commute L R) (hS : S ∈ exists_commute L R) : T * S = S * T := by
  have hT' : ∀ y, T * ad L R y = ad L R y * T := hT
  have hS' : ∀ y, S * ad L R y = ad L R y * S := hS
  have hT'' : ∀ y M, T * (ad L R y * M) = ad L R y * (T * M) := fun y M => by rw [← mul_assoc, hT', mul_assoc]
  have hS'' : ∀ y M, S * (ad L R y * M) = ad L R y * (S * M) := fun y M => by rw [← mul_assoc, hS', mul_assoc]
  have hD : T * S - S * T ∈ exists_commute L R := by
    show ∀ y, (T * S - S * T) * ad L R y = ad L R y * (T * S - S * T)
    intro y
    simp only [sub_mul, mul_sub, mul_assoc, hS', hT', hT'', hS'']
  have h0 : ∀ x, (T * S - S * T) *ᵥ x = 0 := fun x => almost_complex_lattice_automorphic.L.ad_trivial_kernel h (by
    rw [ad_module_action L hD, sub_mul, mul_assoc, hS' x, ← mul_assoc, ← ad_module_action L hT, mul_assoc, ← ad_module_action L hT, hS',
      sub_self])
  exact sub_eq_zero.1 (Matrix.toLin'.injective (LinearMap.ext fun x => by
    rw [Matrix.toLin'_apply, h0 x, map_zero, LinearMap.zero_apply]))

theorem matrix_map_mul_ring_equiv {a b c : Type} [Fintype b] (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) (B : Matrix b c ℂ) :
    (A * B).map σ = A.map σ * B.map σ := Matrix.map_mul (f := (σ : ℂ →+* ℂ))

theorem matrix_map_symm_then_map_id {a b : Type} (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) : (A.map σ.symm).map σ = A := by
  ext i j; simp

theorem matrix_map_smul_ring_equiv {a b : Type} (σ : ℂ ≃+* ℂ) (z : ℂ) (A : Matrix a b ℂ) : (z • A).map σ = σ z • A.map σ := by
  ext i j; simp

theorem ad_map_ring_equiv (L : structure_alt_jac n) (σ : ℂ ≃+* ℂ) (x : vec_2 n ℂ) :
    (ad L ℂ x).map σ = ad L ℂ (fun i => σ (x i)) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem int_to_complex_map_ring_equiv_invariant {a b : Type} (σ : ℂ ≃+* ℂ) (A : Matrix a b ℤ) : (matrix_int_cast ℂ A).map σ = matrix_int_cast ℂ A := by
  ext i j; simp [matrix_int_cast]

theorem algebra_mem_map_ring_equiv (L : structure_alt_jac n) (σ : ℂ ≃+* ℂ) {T : sq_matrix n ℂ} (hT : T ∈ exists_commute L ℂ) : T.map σ ∈ exists_commute L ℂ := by
  have hT' : ∀ y, T * ad L ℂ y = ad L ℂ y * T := hT
  show ∀ x, T.map σ * ad L ℂ x = ad L ℂ x * T.map σ
  intro x
  have e : ad L ℂ x = (ad L ℂ (fun i => σ.symm (x i))).map σ := by rw [ad_map_ring_equiv]; simp
  rw [e, ← matrix_map_mul_ring_equiv, ← matrix_map_mul_ring_equiv, hT']

structure morrish_okamoto_structure (L : structure_alt_jac n) (L₁ : structure_alt_jac n₁) (J : Matrix (Fin n₁) (Fin n) ℂ) (J' : Matrix (Fin n) (Fin n₁) ℂ)
    (ε : sq_matrix n ℂ) : Prop where
  a : J' * J = ε
  b : J * ε = J
  c : ε * J' = J'
  d : J * J' ∈ exists_commute L₁ ℂ
  e : ∀ ω ∈ exists_commute L₁ ℂ, ∃ z : ℂ, ω * J = z • J
  f : ∀ x, ad L₁ ℂ (J *ᵥ x) = J * ad L ℂ x * J'
  g : ε ∈ exists_commute L ℂ

variable {L : structure_alt_jac n} {L₁ : structure_alt_jac n₁} {J : Matrix (Fin n₁) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin n₁) ℂ} {ε : sq_matrix n ℂ}

theorem morrish_okamoto_structure.iterated_power_tower_bounded_height_finiteness (h : morrish_okamoto_structure L L₁ J J' ε) (σ : ℂ ≃+* ℂ) : morrish_okamoto_structure L L₁ (J.map σ) (J'.map σ) (ε.map σ) where
  a := by rw [← matrix_map_mul_ring_equiv, h.a]
  b := by rw [← matrix_map_mul_ring_equiv, h.b]
  c := by rw [← matrix_map_mul_ring_equiv, h.c]
  d := by rw [← matrix_map_mul_ring_equiv]; exact algebra_mem_map_ring_equiv L₁ σ h.d
  e ω hω := by
    obtain ⟨z, hz⟩ := h.e (ω.map σ.symm) (algebra_mem_map_ring_equiv L₁ σ.symm hω)
    refine ⟨σ z, ?_⟩
    have h1 := congrArg (fun M => M.map σ) hz
    simp only [matrix_map_mul_ring_equiv, matrix_map_symm_then_map_id, matrix_map_smul_ring_equiv] at h1
    exact h1
  f x := by
    have h1 := congrArg (fun M => M.map σ) (h.f (fun i => σ.symm (x i)))
    simp only [matrix_map_mul_ring_equiv, ad_map_ring_equiv] at h1
    have e1 : (fun i => σ ((J *ᵥ fun i => σ.symm (x i)) i)) = J.map σ *ᵥ x := by
      ext i; simp [Matrix.mulVec, dotProduct, map_sum]
    have e2 : (fun i => σ (σ.symm (x i))) = x := by ext i; simp
    rw [e1, e2] at h1
    exact h1
  g := algebra_mem_map_ring_equiv L σ h.g

theorem morrish_okamoto_structure.morrish_okamoto_Jprime_mul_J_Jprime (h : morrish_okamoto_structure L L₁ J J' ε) : J' * (J * J') = J' := by rw [← Matrix.mul_assoc, h.a, h.c]

theorem morrish_okamoto_structure.morrish_okamoto_J_Jprime_J (h : morrish_okamoto_structure L L₁ J J' ε) : J * J' * J = J := by rw [Matrix.mul_assoc, h.a, h.b]

theorem morrish_okamoto_structure.exp_decay_factor (h : morrish_okamoto_structure L L₁ J J' ε) : ε * ε = ε := by
  calc ε * ε = (J' * J) * ε := by rw [h.a]
    _ = J' * (J * ε) := Matrix.mul_assoc _ _ _
    _ = ε := by rw [h.b, h.a]

theorem morrish_okamoto_structure.e' (h : morrish_okamoto_structure L L₁ J J' ε) {y₁ : vec_2 n₁ ℝ} (hL₁ : y₁ ∈ special_mu_set L₁) {ω : sq_matrix n₁ ℂ} (hω : ω ∈ exists_commute L₁ ℂ) {z : ℂ}
    (hz : ω * J = z • J) : J' * ω = z • J' := by
  calc J' * ω = (J' * (J * J')) * ω := by rw [h.morrish_okamoto_Jprime_mul_J_Jprime]
    _ = J' * (ω * (J * J')) := by rw [Matrix.mul_assoc, centralizer_commutative_weight_decomposition_proximity hL₁ h.d hω]
    _ = J' * ((ω * J) * J') := by rw [Matrix.mul_assoc ω]
    _ = z • (J' * (J * J')) := by rw [hz, Matrix.smul_mul, Matrix.mul_smul]
    _ = z • J' := by rw [h.morrish_okamoto_Jprime_mul_J_Jprime]
end section_name_50

section section_label_2
variable {n n₁ : ℕ}

theorem ad_map_ring_hom_weight_decomposition_proximity (L : structure_alt_jac n) {K : Type} [Field K] (κ : K →+* ℂ) (x : vec_2 n K) :
    (ad L K x).map κ = ad L ℂ (fun i => κ (x i)) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem algebra_mem_map_ring_hom (L : structure_alt_jac n) {K : Type} [Field K] (κ : K →+* ℂ) {T : sq_matrix n K} (hT : T ∈ exists_commute L K) :
    T.map κ ∈ exists_commute L ℂ := by
  rw [centralizer_commute_iff_weight_decomposition_proximity] at hT ⊢
  intro i
  have h1 := congrArg (fun M => M.map κ) (hT i)
  simp only [Matrix.map_mul (f := κ)] at h1
  have e : ((L.c i).map (Int.cast : ℤ → K)).map κ = (L.c i).map (Int.cast : ℤ → ℂ) := by ext; simp
  rw [e] at h1
  exact h1

theorem commutant_with_rational_algebra_implies_commutant (L : structure_alt_jac n) {T : sq_matrix n ℂ} (hT : T ∈ exists_commute L ℂ) {M : sq_matrix n ℂ}
    (hM : ∀ ω : sq_matrix n ℚ, ω ∈ exists_commute L ℚ → M * ω.map (Rat.cast : ℚ → ℂ) = ω.map (Rat.cast : ℚ → ℂ) * M) : M * T = T * M := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℂ
  let f : Module.Basis.ofVectorSpaceIndex ℚ ℂ → sq_matrix n ℚ := fun b => T.map (fun z => B.repr z b)
  have key : ∀ b (z : ℂ) (m : ℤ), B.repr (z * (m : ℂ)) b = B.repr z b * m := fun b z m => by
    have : z * (m : ℂ) = ((m : ℚ)) • z := by rw [Rat.smul_def]; push_cast; ring
    rw [this, map_smul]; simp [mul_comm]
  have strict_fderiv_matrix_exp : ∀ b (z : ℂ) (m : ℤ), B.repr ((m : ℂ) * z) b = m * B.repr z b := fun b z m => by
    rw [mul_comm, key, mul_comm]
  have hf : ∀ b, f b ∈ exists_commute L ℚ := fun b => by
    rw [centralizer_commute_iff_weight_decomposition_proximity] at hT ⊢
    intro i
    ext p q
    have h1 := congrArg (fun M : sq_matrix n ℂ => B.repr (M p q) b) (hT i)
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, key, strict_fderiv_matrix_exp] at h1
    simpa [f, Matrix.mul_apply] using h1
  let S : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℂ) := Finset.univ.biUnion fun p : Fin n × Fin n => (B.repr (T p.1 p.2)).support
  have hT' : T = ∑ b ∈ S, (B b : ℂ) • (f b).map (Rat.cast : ℚ → ℂ) := by
    ext p q
    have hsub : (B.repr (T p q)).support ⊆ S := fun b hb => Finset.mem_biUnion.2 ⟨(p, q), Finset.mem_univ _, hb⟩
    have h1 := B.linearCombination_repr (T p q)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub (fun i a => a • B i) (fun _ _ => zero_smul _ _)] at h1
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, f]
    conv_lhs => rw [← h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Rat.smul_def, mul_comm]
  rw [hT', Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hM _ (hf b)]

theorem integer_orthogonal_in_algebra {D : data_bundle_almost_complex_lattice_automorphic} {O : sq_matrix D.n ℤ} (h : E.commutant_of_lie_element D ⊤ O) (R : Type) [Field R] : matrix_int_cast R O ∈ exists_commute D.L R := by
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ i, O * D.L.c i = D.L.c i * O := fun i => by
    ext p j
    have e0 : (D.L.c i).map (Int.cast : ℤ → ℤ) = D.L.c i := by ext; simp
    have h1 := (h (Pi.single i 1) Submodule.mem_top).2 (Pi.single j 1) Submodule.mem_top
    rw [ad_single_basis, e0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one] at h1
    have h2 := congrFun h1 p
    simpa [Matrix.col_apply, Matrix.transpose_apply] using h2
  rw [centralizer_commute_iff_weight_decomposition_proximity]
  intro i
  have e : (O * D.L.c i).map (Int.castRingHom R) = (D.L.c i * O).map (Int.castRingHom R) := by rw [one_point_weighted_sum_probabilistic_independence_bounds i]
  rw [Matrix.map_mul, Matrix.map_mul] at e
  exact e

theorem char_poly_mul {a b c : Type} [Fintype b] (R : Type) [CommRing R] (A : Matrix a b ℤ) (B : Matrix b c ℤ) :
    matrix_int_cast R (A * B) = matrix_int_cast R A * matrix_int_cast R B := Matrix.map_mul (f := Int.castRingHom R)

theorem p_o_i_k_x_identity (P O K' : sq_matrix n₁ ℂ) (ι' prime_2 : Matrix (Fin n₁) (Fin n) ℂ) (k : sq_matrix n ℂ) (X : Matrix (Fin n) (Fin n₁) ℂ)
    (z : ℂ) (h_prime_ideal : P * O = O * P) (h_inj_4 : P * ι' = prime_2) (hz : O * prime_2 = z • prime_2) (hK : K' * prime_2 = prime_2 * k) :
    P * (O * ι' * k * X) = K' * (P * (O * ι' * X)) := by
  calc P * (O * ι' * k * X) = (P * O) * ι' * k * X := by simp only [Matrix.mul_assoc]
    _ = O * (P * ι') * k * X := by rw [h_prime_ideal]; simp only [Matrix.mul_assoc]
    _ = (O * prime_2) * k * X := by rw [h_inj_4]
    _ = z • (prime_2 * k * X) := by rw [hz]; simp only [Matrix.smul_mul]
    _ = z • (K' * prime_2 * X) := by rw [hK]
    _ = K' * ((O * prime_2) * X) := by rw [hz]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    _ = K' * (O * (P * ι') * X) := by rw [h_inj_4]
    _ = K' * (P * (O * ι' * X)) := by
        rw [show P * (O * ι' * X) = O * (P * ι') * X by
          rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P O, h_prime_ideal]; simp only [Matrix.mul_assoc]]
end section_label_2

section section_name_53
variable {D D₁ : data_bundle_almost_complex_lattice_automorphic} {F : vector_field_and_frame_conditions} {ε : sq_matrix D.n ℂ} {q : ℕ} (b : transfer_data_structure_weight_decomposition_proximity D D₁ F ε q)

theorem epsilon_in_L_implies_J_property (hε : ε ∈ exists_commute D.L ℂ) : morrish_okamoto_structure D.L D₁.L b.J b.J' ε :=
  ⟨b.pair_element.1, b.pair_element.2.1, b.pair_element.2.2.1, b.pair_element.2.2.2.2.1, b.pair_element.2.2.2.2.2.1, b.pair_element.2.2.2.2.2.2, hε⟩

theorem J_map_mul_J'_map_mul_eq_J_map (σ : ℂ ≃+* ℂ) : b.J.map σ * b.J'.map σ * matrix_int_cast ℂ b.ι = b.J.map σ := by
  have h1 := congrArg (fun M => M.map σ) b.pair_element.2.2.2.1
  simp only [matrix_map_mul_ring_equiv, int_to_complex_map_ring_equiv_invariant] at h1
  exact h1

theorem J'_map_mul_eq_epsilon_map (hε : ε ∈ exists_commute D.L ℂ) (σ : ℂ ≃+* ℂ) : b.J'.map σ * matrix_int_cast ℂ b.ι = ε.map σ := by
  have h := (epsilon_in_L_implies_J_property b hε).iterated_power_tower_bounded_height_finiteness σ
  calc b.J'.map σ * matrix_int_cast ℂ b.ι = (b.J'.map σ * (b.J.map σ * b.J'.map σ)) * matrix_int_cast ℂ b.ι := by rw [h.morrish_okamoto_Jprime_mul_J_Jprime]
    _ = b.J'.map σ * (b.J.map σ * b.J'.map σ * matrix_int_cast ℂ b.ι) := by simp only [Matrix.mul_assoc]
    _ = ε.map σ := by rw [J_map_mul_J'_map_mul_eq_J_map, h.a]

theorem sum_O_charPoly_X_eq_one : ∑ i, matrix_int_cast ℂ (b.O i) * matrix_int_cast ℂ b.ι * matrix_int_cast ℂ (b.X i) = 1 := by
  have h1 := congrArg (fun M => M.map (Int.cast : ℤ → ℂ)) b.one.1
  ext p q
  have h2 := congrFun (congrFun h1 p) q
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, matrix_int_cast] at h2 ⊢
  push_cast at h2
  exact h2

theorem sum_O_mul_X_eq_one_field (K : Type) [Field K] : ∑ i, matrix_int_cast K (b.O i * b.ι) * matrix_int_cast K (b.X i) = 1 := by
  have h1 := congrArg (fun M => M.map (Int.cast : ℤ → K)) b.one.1
  ext p q
  have h2 := congrFun (congrFun h1 p) q
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, matrix_int_cast] at h2 ⊢
  push_cast at h2 ⊢
  exact h2

theorem exists_unique_tau0_with_idempotent_properties (ρ : ℂ ≃+* ℂ) : ∃ τ₀ ∈ b.s, is_vanishing_on_set F ρ τ₀ ∧ (∀ t ∈ b.s, is_vanishing_on_set F ρ t → t = τ₀) ∧ b.J.map ρ = b.J.map τ₀ ∧
    b.J'.map ρ = b.J'.map τ₀ ∧ ∀ τ ∈ b.s, τ ≠ τ₀ → b.J'.map ρ * b.J.map τ = 0 := by
  obtain ⟨τ₀, ⟨h0s, spectrum_bound⟩, hu⟩ := (b.rat.2.2.2.2.1 ρ).2
  refine ⟨τ₀, h0s, spectrum_bound, fun t ht ha => hu t ⟨ht, ha⟩, ?_, ?_, ?_⟩
  · ext i j; exact spectrum_bound _ (b.rat.1 i j)
  · ext i j; exact spectrum_bound _ (b.rat.2.1 i j)
  · intro τ hτ kernel_nonzero
    have hna : ¬ is_vanishing_on_set F (τ.trans ρ.symm) (.refl ℂ) := fun h_sum_le_tower => kernel_nonzero (hu τ ⟨hτ, fun z hz => by
      have := h_sum_le_tower z hz
      simp only [RingEquiv.trans_apply, RingEquiv.refl_apply] at this
      rw [show ρ z = ρ (ρ.symm (τ z)) by rw [this], RingEquiv.apply_symm_apply]⟩)
    have h1 := congrArg (fun M => M.map ρ) ((b.rat.2.2.2.2.1 (τ.trans ρ.symm)).1 hna)
    simp only [matrix_map_mul_ring_equiv] at h1
    have e : (b.J.map (τ.trans ρ.symm)).map ρ = b.J.map τ := by ext; simp
    rw [e] at h1
    simpa using h1

theorem J'_map_sigma_mul_J_map_tau_eq_zero {σ : ℂ ≃+* ℂ} (hσ : σ ∈ b.s) : ∀ τ ∈ b.s, τ ≠ σ → b.J'.map σ * b.J.map τ = 0 := by
  obtain ⟨τ₀, _, -, hu, -, -, ho⟩ := exists_unique_tau0_with_idempotent_properties b σ
  have e := hu σ hσ (fun _ _ => rfl)
  subst e
  exact ho
end section_name_53

section idempotent_decomposition_weight_decomposition_proximity
variable {D D₁ : data_bundle_almost_complex_lattice_automorphic} {F : vector_field_and_frame_conditions} {ε : sq_matrix D.n ℂ} {q : ℕ} (b : transfer_data_structure_weight_decomposition_proximity D D₁ F ε q)

def idempotent_decomposition_weight_decomposition_proximity (kf : (ℂ ≃+* ℂ) → sq_matrix D.n ℂ) : sq_matrix D₁.n ℂ := ∑ σ ∈ b.s, b.J.map σ * kf σ * b.J'.map σ

include b in
theorem F_epsilon_holds : matrix_entries_in_field_weight_decomposition_proximity F ε := fun i j => by
  rw [← b.pair_element.1, Matrix.mul_apply]
  exact IntermediateField.sum_mem _ fun r _ => IntermediateField.mul_mem _ (b.rat.2.1 i r) (b.rat.1 r j)

variable (hε : ε ∈ exists_commute D.L ℂ)
include hε

theorem central_element_ext_equals_decomposition (k : sq_matrix D.n ℂ) (hk : ∀ T ∈ exists_commute D.L ℂ, k * T = T * k) : b.ext ℂ k = idempotent_decomposition_weight_decomposition_proximity b fun _ => k := by
  have hs : ∑ σ ∈ b.s, (b.J * b.J').map σ = 1 := b.rat.2.2.2.2.2
  have affine_transform : ∀ σ ∈ b.s, (b.J * b.J').map σ * b.ext ℂ k = b.J.map σ * k * b.J'.map σ := by
    intro σ _
    have h := (epsilon_in_L_implies_J_property b hε).iterated_power_tower_bounded_height_finiteness σ
    have hP : (b.J * b.J').map σ = b.J.map σ * b.J'.map σ := matrix_map_mul_ring_equiv _ _ _
    have hK : b.J.map σ * k * b.J'.map σ * b.J.map σ = b.J.map σ * k := by
      rw [Matrix.mul_assoc (b.J.map σ * k), h.a, Matrix.mul_assoc, hk _ h.g, ← Matrix.mul_assoc, h.b]
    have h_inj_4 := J_map_mul_J'_map_mul_eq_J_map b σ
    rw [hP]
    unfold transfer_data_structure_weight_decomposition_proximity.ext
    rw [Matrix.mul_sum]
    have term : ∀ i, b.J.map σ * b.J'.map σ * (matrix_int_cast ℂ (b.O i * b.ι) * k * matrix_int_cast ℂ (b.X i)) =
        b.J.map σ * k * b.J'.map σ * (b.J.map σ * b.J'.map σ * (matrix_int_cast ℂ (b.O i) * matrix_int_cast ℂ b.ι * matrix_int_cast ℂ (b.X i))) := fun i => by
      obtain ⟨z, hz⟩ := h.e _ (integer_orthogonal_in_algebra (b.one.2 i) ℂ)
      rw [char_poly_mul]
      exact p_o_i_k_x_identity _ _ _ _ _ k _ z (centralizer_commutative_weight_decomposition_proximity D₁.mem h.d (integer_orthogonal_in_algebra (b.one.2 i) ℂ)) h_inj_4 hz hK
    rw [Finset.sum_congr rfl fun i _ => term i, ← Matrix.mul_sum, ← Matrix.mul_sum, sum_O_charPoly_X_eq_one, Matrix.mul_one,
      ← Matrix.mul_assoc, hK]
  calc b.ext ℂ k = (∑ σ ∈ b.s, (b.J * b.J').map σ) * b.ext ℂ k := by rw [hs, Matrix.one_mul]
    _ = idempotent_decomposition_weight_decomposition_proximity b (fun _ => k) := by rw [Matrix.sum_mul]; exact Finset.sum_congr rfl affine_transform

variable (kf : (ℂ ≃+* ℂ) → sq_matrix D.n ℂ)

theorem decomposition_mul_J_map_eq_J_map_kf_epsilon {τ : ℂ ≃+* ℂ} (hτ : τ ∈ b.s) : idempotent_decomposition_weight_decomposition_proximity b kf * b.J.map τ = b.J.map τ * kf τ * ε.map τ := by
  unfold idempotent_decomposition_weight_decomposition_proximity
  rw [Matrix.sum_mul, Finset.sum_eq_single τ]
  · rw [Matrix.mul_assoc (b.J.map τ * kf τ), ((epsilon_in_L_implies_J_property b hε).iterated_power_tower_bounded_height_finiteness τ).a]
  · intro σ hσ kernel_nonzero
    rw [Matrix.mul_assoc (b.J.map σ * kf σ), J'_map_sigma_mul_J_map_tau_eq_zero b hσ τ hτ (Ne.symm kernel_nonzero), Matrix.mul_zero]
  · intro h; exact absurd hτ h

theorem exists_tau0_J'_map_decomposition_identity (hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ) (ρ : ℂ ≃+* ℂ) :
    ∃ τ₀ ∈ b.s, is_vanishing_on_set F ρ τ₀ ∧ b.J'.map ρ * idempotent_decomposition_weight_decomposition_proximity b kf = kf τ₀ * b.J'.map ρ := by
  obtain ⟨τ₀, h0, ha, -, left_kernel_of_one_minus_eps, hJ', ho⟩ := exists_unique_tau0_with_idempotent_properties b ρ
  have h := (epsilon_in_L_implies_J_property b hε).iterated_power_tower_bounded_height_finiteness τ₀
  have h_eps_rho_pos : ε.map ρ = ε.map τ₀ := by ext i j; exact ha _ (F_epsilon_holds b i j)
  refine ⟨τ₀, h0, ha, ?_⟩
  unfold idempotent_decomposition_weight_decomposition_proximity
  rw [Matrix.mul_sum, Finset.sum_eq_single τ₀]
  · rw [hJ', ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.a, ← hk _ h0, Matrix.mul_assoc, h.c]
  · intro σ hσ kernel_nonzero
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ho σ hσ kernel_nonzero, Matrix.zero_mul, Matrix.zero_mul]
  · intro h; exact absurd h0 h

theorem J'_map_sigma_commutes_decomposition (hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ) {σ : ℂ ≃+* ℂ} (hσ : σ ∈ b.s) :
    b.J'.map σ * idempotent_decomposition_weight_decomposition_proximity b kf = kf σ * b.J'.map σ := by
  obtain ⟨τ₀, h0, ha, e⟩ := exists_tau0_J'_map_decomposition_identity b hε kf hk σ
  obtain ⟨t, -, -, hu, -⟩ := exists_unique_tau0_with_idempotent_properties b σ
  have e1 := hu σ hσ (fun _ _ => rfl)
  have e2 := hu τ₀ h0 ha
  rw [e, e2.trans e1.symm]

theorem central_element_commutes_decomposition {T : sq_matrix D₁.n ℂ} (hT : T ∈ exists_commute D₁.L ℂ) : T * idempotent_decomposition_weight_decomposition_proximity b kf = idempotent_decomposition_weight_decomposition_proximity b kf * T := by
  unfold idempotent_decomposition_weight_decomposition_proximity
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h := (epsilon_in_L_implies_J_property b hε).iterated_power_tower_bounded_height_finiteness σ
  obtain ⟨z, hz⟩ := h.e T hT
  have hz' := h.e' D₁.mem hT hz
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hz, Matrix.mul_assoc (b.J.map σ * kf σ) (b.J'.map σ) T, hz']
  simp only [Matrix.smul_mul, Matrix.mul_smul]

theorem product_of_sectional_maps_multiplicative (kf' : (ℂ ≃+* ℂ) → sq_matrix D.n ℂ) (hk' : ∀ σ ∈ b.s, kf' σ * ε.map σ = ε.map σ * kf' σ) :
    idempotent_decomposition_weight_decomposition_proximity b kf * idempotent_decomposition_weight_decomposition_proximity b kf' = idempotent_decomposition_weight_decomposition_proximity b (fun σ => kf σ * kf' σ) := by
  calc idempotent_decomposition_weight_decomposition_proximity b kf * idempotent_decomposition_weight_decomposition_proximity b kf' = ∑ σ ∈ b.s, b.J.map σ * kf σ * b.J'.map σ * idempotent_decomposition_weight_decomposition_proximity b kf' := Matrix.sum_mul _ _ _
    _ = ∑ σ ∈ b.s, b.J.map σ * kf σ * (b.J'.map σ * idempotent_decomposition_weight_decomposition_proximity b kf') := by simp only [Matrix.mul_assoc]
    _ = ∑ σ ∈ b.s, b.J.map σ * kf σ * (kf' σ * b.J'.map σ) :=
        Finset.sum_congr rfl fun σ hσ => by rw [J'_map_sigma_commutes_decomposition b hε kf' hk' hσ]
    _ = idempotent_decomposition_weight_decomposition_proximity b (fun σ => kf σ * kf' σ) := by unfold idempotent_decomposition_weight_decomposition_proximity; simp only [Matrix.mul_assoc]

theorem sectional_map_intertwines_ad (hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ)
    (hH : ∀ σ ∈ b.s, ∀ a, kf σ * ad D.L ℂ a = ad D.L ℂ (kf σ *ᵥ a) * kf σ) (y : vec_2 D₁.n ℂ) :
    idempotent_decomposition_weight_decomposition_proximity b kf * ad D₁.L ℂ y = ad D₁.L ℂ (idempotent_decomposition_weight_decomposition_proximity b kf *ᵥ y) * idempotent_decomposition_weight_decomposition_proximity b kf := by
  have hy : y = ∑ τ ∈ b.s, b.J.map τ *ᵥ (b.J'.map τ *ᵥ y) := by
    conv_lhs => rw [← Matrix.one_mulVec y, ← b.rat.2.2.2.2.2]
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [matrix_map_mul_ring_equiv, ← Matrix.mulVec_mulVec]
  have one : ∀ τ ∈ b.s, ∀ a, idempotent_decomposition_weight_decomposition_proximity b kf * ad D₁.L ℂ (b.J.map τ *ᵥ a) =
      ad D₁.L ℂ (idempotent_decomposition_weight_decomposition_proximity b kf *ᵥ (b.J.map τ *ᵥ a)) * idempotent_decomposition_weight_decomposition_proximity b kf := by
    intro τ hτ a
    have h := (epsilon_in_L_implies_J_property b hε).iterated_power_tower_bounded_height_finiteness τ
    have boolean_component_weight : idempotent_decomposition_weight_decomposition_proximity b kf *ᵥ (b.J.map τ *ᵥ a) = b.J.map τ *ᵥ (kf τ *ᵥ (ε.map τ *ᵥ a)) := by
      rw [Matrix.mulVec_mulVec, decomposition_mul_J_map_eq_J_map_kf_epsilon b hε kf hτ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [boolean_component_weight]
    calc idempotent_decomposition_weight_decomposition_proximity b kf * ad D₁.L ℂ (b.J.map τ *ᵥ a) = b.J.map τ * kf τ * ε.map τ * ad D.L ℂ a * b.J'.map τ := by
          rw [h.f, ← Matrix.mul_assoc, ← Matrix.mul_assoc, decomposition_mul_J_map_eq_J_map_kf_epsilon b hε kf hτ]
      _ = b.J.map τ * (kf τ * ad D.L ℂ (ε.map τ *ᵥ a)) * b.J'.map τ := by
          simp only [ad_module_action D.L h.g, Matrix.mul_assoc]
      _ = b.J.map τ * ad D.L ℂ (kf τ *ᵥ (ε.map τ *ᵥ a)) * (kf τ * b.J'.map τ) := by
          rw [hH τ hτ]; simp only [Matrix.mul_assoc]
      _ = b.J.map τ * ad D.L ℂ (kf τ *ᵥ (ε.map τ *ᵥ a)) * (b.J'.map τ * idempotent_decomposition_weight_decomposition_proximity b kf) := by
          rw [J'_map_sigma_commutes_decomposition b hε kf hk hτ]
      _ = ad D₁.L ℂ (b.J.map τ *ᵥ (kf τ *ᵥ (ε.map τ *ᵥ a))) * idempotent_decomposition_weight_decomposition_proximity b kf := by
          simp only [h.f, Matrix.mul_assoc]
  rw [hy, almost_complex_lattice_automorphic.L.ad_finset_sum, Matrix.mulVec_sum, almost_complex_lattice_automorphic.L.ad_finset_sum, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun τ hτ => one τ hτ _

theorem constant_map_commutes_with_embedding (k : sq_matrix D.n ℂ) (hk : ∀ T ∈ exists_commute D.L ℂ, k * T = T * k) :
    idempotent_decomposition_weight_decomposition_proximity b (fun _ => k) * matrix_int_cast ℂ b.ι = matrix_int_cast ℂ b.ι * k := by
  calc idempotent_decomposition_weight_decomposition_proximity b (fun _ => k) * matrix_int_cast ℂ b.ι = ∑ σ ∈ b.s, b.J.map σ * k := by
        unfold idempotent_decomposition_weight_decomposition_proximity
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have h := (epsilon_in_L_implies_J_property b hε).iterated_power_tower_bounded_height_finiteness σ
        rw [Matrix.mul_assoc (b.J.map σ * k), J'_map_mul_eq_epsilon_map b hε, Matrix.mul_assoc, hk _ h.g, ← Matrix.mul_assoc, h.b]
    _ = (∑ σ ∈ b.s, (b.J * b.J').map σ) * matrix_int_cast ℂ b.ι * k := by
        rw [Matrix.sum_mul, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [matrix_map_mul_ring_equiv, J_map_mul_J'_map_mul_eq_J_map]
    _ = matrix_int_cast ℂ b.ι * k := by rw [b.rat.2.2.2.2.2, Matrix.one_mul]
end idempotent_decomposition_weight_decomposition_proximity

section modified_projection
variable {n n₁ : ℕ} {L : structure_alt_jac n} {L₁ : structure_alt_jac n₁} {J : Matrix (Fin n₁) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin n₁) ℂ}
  {ε : sq_matrix n ℂ}

def modified_projection (J : Matrix (Fin n₁) (Fin n) ℂ) (J' : Matrix (Fin n) (Fin n₁) ℂ) (ε : sq_matrix n ℂ) (k : sq_matrix n₁ ℂ) : sq_matrix n ℂ :=
  J' * k * J + (1 - ε)

theorem morrish_okamoto_structure.left_kernel_of_one_minus_eps (h : morrish_okamoto_structure L L₁ J J' ε) : J * (1 - ε) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, h.b, sub_self]
theorem morrish_okamoto_structure.right_kernel_of_one_minus_eps (h : morrish_okamoto_structure L L₁ J J' ε) : (1 - ε) * J' = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, h.c, sub_self]
theorem morrish_okamoto_structure.one_minus_eps_idempotent (h : morrish_okamoto_structure L L₁ J J' ε) : (1 - ε) * (1 - ε) = 1 - ε := by
  rw [sub_mul, one_mul, mul_sub, mul_one, h.exp_decay_factor, sub_self, sub_zero]
theorem morrish_okamoto_structure.eps_times_one_minus_eps_zero (h : morrish_okamoto_structure L L₁ J J' ε) : ε * (1 - ε) = 0 := by rw [mul_sub, mul_one, h.exp_decay_factor, sub_self]
theorem morrish_okamoto_structure.one_minus_eps_commutes_with_ad (h : morrish_okamoto_structure L L₁ J J' ε) : ∀ x, (1 - ε) * ad L ℂ x = ad L ℂ x * (1 - ε) := fun x => by
  rw [sub_mul, mul_sub, one_mul, mul_one, (h.g : ∀ x, ε * ad L ℂ x = ad L ℂ x * ε) x]

variable (h : morrish_okamoto_structure L L₁ J J' ε) {k : sq_matrix n₁ ℂ} (build_W_prime_M_F_from_E : k * (J * J') = (J * J') * k)
include h

include build_W_prime_M_F_from_E in
theorem modified_projection_right_inverse : J' * k = modified_projection J J' ε k * J' := by
  calc J' * k = J' * (J * J') * k := by rw [h.morrish_okamoto_Jprime_mul_J_Jprime]
    _ = J' * (k * (J * J')) := by rw [build_W_prime_M_F_from_E]; simp only [Matrix.mul_assoc]
    _ = modified_projection J J' ε k * J' := by
        unfold modified_projection
        rw [Matrix.add_mul, h.right_kernel_of_one_minus_eps, add_zero]
        simp only [Matrix.mul_assoc]

theorem modified_projection_fixes_complement : modified_projection J J' ε k * (1 - ε) = 1 - ε := by
  unfold modified_projection
  rw [add_mul, Matrix.mul_assoc (J' * k) J (1 - ε), h.left_kernel_of_one_minus_eps, Matrix.mul_zero, zero_add, h.one_minus_eps_idempotent]

include build_W_prime_M_F_from_E in
theorem modified_projection_multiplicative (k' : sq_matrix n₁ ℂ) : modified_projection J J' ε k * modified_projection J J' ε k' = modified_projection J J' ε (k * k') := by
  unfold modified_projection
  have e1 : J' * k * J * (J' * k' * J) = J' * (k * k') * J := by
    calc J' * k * J * (J' * k' * J) = J' * (k * (J * J')) * k' * J := by simp only [Matrix.mul_assoc]
      _ = J' * (J * J') * k * k' * J := by rw [build_W_prime_M_F_from_E]; simp only [Matrix.mul_assoc]
      _ = J' * (k * k') * J := by rw [h.morrish_okamoto_Jprime_mul_J_Jprime]; simp only [Matrix.mul_assoc]
  have coordinate_satisfies_H : J' * k * J * (1 - ε) = 0 := by rw [Matrix.mul_assoc (J' * k) J, h.left_kernel_of_one_minus_eps, Matrix.mul_zero]
  have hz2 : (1 - ε) * (J' * k' * J) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.right_kernel_of_one_minus_eps, Matrix.zero_mul, Matrix.zero_mul]
  rw [add_mul, mul_add, mul_add, e1, coordinate_satisfies_H, hz2, h.one_minus_eps_idempotent, add_zero, zero_add]

theorem modified_projection_preserves_identity : modified_projection J J' ε 1 = 1 := by
  unfold modified_projection
  rw [Matrix.mul_one, h.a, add_sub_cancel]

include build_W_prime_M_F_from_E in
theorem modified_projection_intertwines_ad (hH : ∀ a, k * ad L₁ ℂ a = ad L₁ ℂ (k *ᵥ a) * k) (a : vec_2 n ℂ) :
    modified_projection J J' ε k * ad L ℂ a = ad L ℂ (modified_projection J J' ε k *ᵥ a) * modified_projection J J' ε k := by
  have hg : ∀ x, ε * ad L ℂ x = ad L ℂ x * ε := h.g
  have one_minus_eps_commutes_with_ad : (1 - ε) ∈ exists_commute L ℂ := h.one_minus_eps_commutes_with_ad
  set b' := J' *ᵥ (k *ᵥ (J *ᵥ a)) with hb'
  have coeff_eval_eq : modified_projection J J' ε k *ᵥ a = b' + (1 - ε) *ᵥ a := by
    unfold modified_projection
    rw [Matrix.add_mulVec, hb']
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have h_det_product_inverse : J *ᵥ b' = k *ᵥ (J *ᵥ a) := by
    have e : J * (J' * (k * J)) = k * J := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← build_W_prime_M_F_from_E, Matrix.mul_assoc, h.morrish_okamoto_J_Jprime_J]
    rw [hb']
    simp only [Matrix.mulVec_mulVec, e]
  have h_free_module_equiv : ε *ᵥ b' = b' := by
    rw [hb']
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h.c]
  have h_eps_ad_eq : ε * ad L ℂ b' = ad L ℂ b' := by rw [← ad_module_action L h.g, h_free_module_equiv]
  have hAε : J * ad L ℂ a * ε = J * ad L ℂ a := by
    rw [Matrix.mul_assoc, ← hg a, ← Matrix.mul_assoc, h.b]
  have e1 : J * ad L ℂ b' * J' * k = k * J * ad L ℂ a * J' := by
    calc J * ad L ℂ b' * J' * k = ad L₁ ℂ (J *ᵥ b') * k := by rw [h.f]
      _ = ad L₁ ℂ (k *ᵥ (J *ᵥ a)) * k := by rw [h_det_product_inverse]
      _ = k * ad L₁ ℂ (J *ᵥ a) := (hH _).symm
      _ = k * J * ad L ℂ a * J' := by rw [h.f]; simp only [Matrix.mul_assoc]
  have key : ad L ℂ b' * (J' * k * J) = J' * k * J * ad L ℂ a := by
    calc ad L ℂ b' * (J' * k * J) = ε * ad L ℂ b' * (J' * k * J) := by rw [h_eps_ad_eq]
      _ = J' * (J * ad L ℂ b' * J' * k) * J := by rw [← h.a]; simp only [Matrix.mul_assoc]
      _ = J' * (k * J * ad L ℂ a * J') * J := by rw [e1]
      _ = J' * k * (J * ad L ℂ a * ε) := by rw [← h.a]; simp only [Matrix.mul_assoc]
      _ = J' * k * J * ad L ℂ a := by rw [hAε]; simp only [Matrix.mul_assoc]
  have h_b_ne_zero_2 : ad L ℂ b' * (1 - ε) = 0 := by
    calc ad L ℂ b' * (1 - ε) = ε * ad L ℂ b' * (1 - ε) := by rw [h_eps_ad_eq]
      _ = ad L ℂ b' * ε * (1 - ε) := by rw [hg b']
      _ = 0 := by rw [mul_assoc, h.eps_times_one_minus_eps_zero, mul_zero]
  have sum_bounded_by_next_growth : (1 - ε) * ad L ℂ a * (J' * k * J) = 0 := by
    rw [h.one_minus_eps_commutes_with_ad a, mul_assoc, ← Matrix.mul_assoc (1 - ε) (J' * k) J, ← Matrix.mul_assoc (1 - ε) J' k, h.right_kernel_of_one_minus_eps,
      Matrix.zero_mul, Matrix.zero_mul, mul_zero]
  have opaque_implication_3 : (1 - ε) * ad L ℂ a * (1 - ε) = (1 - ε) * ad L ℂ a := by rw [h.one_minus_eps_commutes_with_ad a, mul_assoc, h.one_minus_eps_idempotent]
  have h_ad_eq : ad L ℂ (modified_projection J J' ε k *ᵥ a) = ad L ℂ b' + (1 - ε) * ad L ℂ a := by
    rw [coeff_eval_eq, almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants, ad_module_action L one_minus_eps_commutes_with_ad]
  rw [h_ad_eq]
  show (J' * k * J + (1 - ε)) * ad L ℂ a = (ad L ℂ b' + (1 - ε) * ad L ℂ a) * (J' * k * J + (1 - ε))
  calc (J' * k * J + (1 - ε)) * ad L ℂ a = J' * k * J * ad L ℂ a + (1 - ε) * ad L ℂ a := add_mul _ _ _
    _ = ad L ℂ b' * (J' * k * J) + ad L ℂ b' * (1 - ε) +
        ((1 - ε) * ad L ℂ a * (J' * k * J) + (1 - ε) * ad L ℂ a * (1 - ε)) := by
        rw [key, h_b_ne_zero_2, sum_bounded_by_next_growth, opaque_implication_3, add_zero, zero_add]
    _ = (ad L ℂ b' + (1 - ε) * ad L ℂ a) * (J' * k * J + (1 - ε)) := by rw [add_mul, mul_add, mul_add]

theorem eps_is_eigenvector_of_ad {y₀ : vec_2 n ℝ} (hL : y₀ ∈ special_mu_set L) {y₁ : vec_2 n₁ ℝ} (hL₁ : y₁ ∈ special_mu_set L₁) {T : sq_matrix n ℂ} (hT : T ∈ exists_commute L ℂ) :
    ∃ z : ℂ, T * ε = z • ε := by
  have h_inv_t_bound : T * ε = ε * T := centralizer_commutative_weight_decomposition_proximity hL hT h.g
  have hT' : ∀ x, T * ad L ℂ x = ad L ℂ x * T := hT
  have hg : ∀ x, ε * ad L ℂ x = ad L ℂ x * ε := h.g
  have hP : ∀ x, J * J' * ad L₁ ℂ x = ad L₁ ℂ x * (J * J') := h.d
  have h_q_plus_one_bound : (1 - J * J') ∈ exists_commute L₁ ℂ := fun x => by rw [sub_mul, mul_sub, one_mul, mul_one, hP x]
  have aeval_val_le_one : ∀ x, (1 - J * J') * ad L₁ ℂ x = ad L₁ ℂ x * (1 - J * J') := h_q_plus_one_bound
  have integer_matrix_one : J * T * J' * (1 - J * J') = 0 := by
    rw [mul_sub, mul_one, Matrix.mul_assoc (J * T) J' (J * J'), h.morrish_okamoto_Jprime_mul_J_Jprime, sub_self]
  have total_scale : (1 - J * J') * (J * T * J') = 0 := by
    have e : J * J' * (J * T * J') = J * T * J' := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.morrish_okamoto_J_Jprime_J]
    rw [sub_mul, one_mul, e, sub_self]
  have hc : ∀ c, J * T * J' * (J * ad L ℂ c * J') = J * ad L ℂ c * J' * (J * T * J') := fun c => by
    calc J * T * J' * (J * ad L ℂ c * J') = J * (T * (ε * ad L ℂ c)) * J' := by
          rw [← h.a]; simp only [Matrix.mul_assoc]
      _ = J * (ad L ℂ c * (ε * T)) * J' := by
          rw [hg c, ← mul_assoc, hT' c, mul_assoc, ← h_inv_t_bound, h_inv_t_bound]
      _ = J * ad L ℂ c * J' * (J * T * J') := by rw [← h.a]; simp only [Matrix.mul_assoc]
  have hT₁ : J * T * J' ∈ exists_commute L₁ ℂ := by
    show ∀ y, J * T * J' * ad L₁ ℂ y = ad L₁ ℂ y * (J * T * J')
    intro y
    have hy : ad L₁ ℂ y = J * ad L ℂ (J' *ᵥ y) * J' + (1 - J * J') * ad L₁ ℂ y := by
      rw [← h.f, ← ad_module_action L₁ h_q_plus_one_bound, ← almost_complex_lattice_automorphic.L.ad_additive_adjoint_structure_constants, Matrix.mulVec_mulVec, sub_mulVec, one_mulVec, add_sub_cancel]
    rw [hy, mul_add, add_mul, hc, ← mul_assoc, integer_matrix_one, zero_mul, aeval_val_le_one y, mul_assoc, total_scale, mul_zero]
  obtain ⟨z, hz⟩ := h.e _ hT₁
  refine ⟨z, ?_⟩
  have e2 : J' * (J * T * J' * J) = T * ε := by
    calc J' * (J * T * J' * J) = (J' * J) * T * (J' * J) := by simp only [Matrix.mul_assoc]
      _ = T * ε := by rw [h.a, ← h_inv_t_bound, mul_assoc, h.exp_decay_factor]
  rw [← e2, hz, Matrix.mul_smul, h.a]

theorem modified_projection_commutes_with_ad {y₀ : vec_2 n ℝ} (hL : y₀ ∈ special_mu_set L) {y₁ : vec_2 n₁ ℝ} (hL₁ : y₁ ∈ special_mu_set L₁) {T : sq_matrix n ℂ} (hT : T ∈ exists_commute L ℂ) :
    T * modified_projection J J' ε k = modified_projection J J' ε k * T := by
  obtain ⟨z, hz⟩ := eps_is_eigenvector_of_ad h hL hL₁ hT
  have h_inv_t_bound : T * ε = ε * T := centralizer_commutative_weight_decomposition_proximity hL hT h.g
  have h_extra_21 : T * J' = z • J' := by rw [← h.c, ← Matrix.mul_assoc, hz, Matrix.smul_mul]
  have equiv_invariance : J * T = z • J := by rw [← h.b, Matrix.mul_assoc, ← h_inv_t_bound, hz, Matrix.mul_smul]
  unfold modified_projection
  rw [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, h_inv_t_bound, ← Matrix.mul_assoc T (J' * k) J,
    ← Matrix.mul_assoc T J' k, h_extra_21, Matrix.mul_assoc (J' * k) J T, equiv_invariance]
  simp only [Matrix.smul_mul, Matrix.mul_smul]
end modified_projection

section h_section_21
variable {n : ℕ}

theorem int_intertwining_iff_basis_vectors {L : structure_alt_jac n} {R : Type} [CommRing R] {g : sq_matrix n R} :
    almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L g ↔ ∀ i, g * (L.c i).map (Int.cast : ℤ → R) = ad L R (g *ᵥ Pi.single i 1) * g := by
  constructor
  · intro h i
    have h' : ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g := h
    have := h' (Pi.single i 1)
    rwa [ad_single_basis] at this
  · intro h
    show ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g
    intro x
    have e1 : x = ∑ i, x i • (Pi.single i 1 : Fin n → R) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc g * ad L R x = g * ad L R (∑ i, x i • Pi.single i 1) := by rw [← e1]
      _ = ∑ i, x i • (g * (L.c i).map (Int.cast : ℤ → R)) := by
          rw [almost_complex_lattice_automorphic.L.ad_finset_sum, Finset.mul_sum]; simp only [almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, ad_single_basis, Matrix.mul_smul]
      _ = ∑ i, x i • (ad L R (g *ᵥ Pi.single i 1) * g) := by simp only [h]
      _ = ad L R (g *ᵥ ∑ i, x i • Pi.single i 1) * g := by
          rw [Matrix.mulVec_sum, almost_complex_lattice_automorphic.L.ad_finset_sum, Finset.sum_mul]
          simp only [Matrix.mulVec_smul, almost_complex_lattice_automorphic.L.ad_smul_linear_bilinear_symplectic_bounds, Matrix.smul_mul]
      _ = ad L R (g *ᵥ x) * g := by rw [← e1]

theorem ring_hom_commutes_with_basis_vector {K : Type} [Field K] (κ : K →+* ℂ) (g : sq_matrix n K) (i : Fin n) :
    (fun j => κ ((g *ᵥ Pi.single i 1) j)) = g.map κ *ᵥ Pi.single i 1 := by
  ext j
  rw [RingHom.map_mulVec]
  congr 1
  ext m
  by_cases hm : m = i
  · subst hm; simp
  · simp [Pi.single_apply, hm]

theorem intertwining_lifts_via_complex_embedding {L : structure_alt_jac n} {K : Type} [Field K] (κ : K →+* ℂ) {g : sq_matrix n K}
    (h : ∀ y, g.map κ * ad L ℂ y = ad L ℂ (g.map κ *ᵥ y) * g.map κ) : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L g := by
  rw [int_intertwining_iff_basis_vectors]
  intro i
  refine Matrix.map_injective κ.injective ?_
  simp only [Matrix.map_mul (f := κ), ad_map_ring_hom_weight_decomposition_proximity]
  have e1 : ((L.c i).map (Int.cast : ℤ → K)).map κ = (L.c i).map (Int.cast : ℤ → ℂ) := by ext; simp
  rw [e1, ring_hom_commutes_with_basis_vector, ← ad_single_basis L ℂ i]
  exact h _

theorem intertwining_maps_to_complex {L : structure_alt_jac n} {K : Type} [Field K] (κ : K →+* ℂ) {g : sq_matrix n K} (h : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L g) :
    ∀ y, g.map κ * ad L ℂ y = ad L ℂ (g.map κ *ᵥ y) * g.map κ := by
  have hC : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L (g.map κ) := by
    rw [int_intertwining_iff_basis_vectors] at h ⊢
    intro i
    have h1 := congrArg (fun M => M.map κ) (h i)
    simp only [Matrix.map_mul (f := κ), ad_map_ring_hom_weight_decomposition_proximity] at h1
    have e1 : ((L.c i).map (Int.cast : ℤ → K)).map κ = (L.c i).map (Int.cast : ℤ → ℂ) := by ext; simp
    rw [e1, ring_hom_commutes_with_basis_vector] at h1
    exact h1
  exact hC

theorem commuting_lifts_to_complex {L : structure_alt_jac n} {K : Type} [Field K] (κ : K →+* ℂ) {g : sq_matrix n K}
    (h : ∀ T ∈ exists_commute L ℂ, T * g.map κ = g.map κ * T) : ∀ T ∈ exists_commute L K, T * g = g * T := fun T hT =>
  Matrix.map_injective κ.injective (by simp only [Matrix.map_mul (f := κ)]; exact h _ (algebra_mem_map_ring_hom L κ hT))

theorem commuting_pushes_to_complex (L : structure_alt_jac n) (K : Type) [Field K] (κ : K →+* ℂ) {k : sq_matrix n K}
    (hk : ∀ T ∈ exists_commute L K, T * k = k * T) : ∀ T ∈ exists_commute L ℂ, k.map κ * T = T * k.map κ := by
  haveI : CharZero K := RingHom.charZero κ
  intro T hT
  refine commutant_with_rational_algebra_implies_commutant L hT fun ω hω => ?_
  have co_intertwining_map : ω.map (Rat.cast : ℚ → K) ∈ exists_commute L K := by
    rw [centralizer_commute_iff_weight_decomposition_proximity] at hω ⊢
    intro i
    have h1 := congrArg (fun M => M.map (Rat.castHom K)) (hω i)
    simp only [Matrix.map_mul (f := Rat.castHom K)] at h1
    have e : ((L.c i).map (Int.cast : ℤ → ℚ)).map (Rat.castHom K) = (L.c i).map (Int.cast : ℤ → K) := by ext; simp
    rw [e] at h1
    exact h1
  have h1 := congrArg (fun M => M.map κ) (hk _ co_intertwining_map)
  simp only [Matrix.map_mul (f := κ)] at h1
  have e : (ω.map (Rat.cast : ℚ → K)).map κ = ω.map (Rat.cast : ℚ → ℂ) := by ext; simp
  rw [e] at h1
  exact h1.symm

theorem group_element_satisfies_intertwining_and_commuting {L : structure_alt_jac n} {K : Type} [Field K] {g : GL (Fin n) K} (hg : g ∈ G L K) :
    almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L (g : sq_matrix n K) ∧ almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L ((g⁻¹ : GL (Fin n) K) : sq_matrix n K) ∧ (∀ T ∈ exists_commute L K, T * (g : sq_matrix n K) = g * T) ∧
      ∀ T ∈ exists_commute L K, T * ((g⁻¹ : GL (Fin n) K) : sq_matrix n K) = (g⁻¹ : GL (Fin n) K) * T := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨a1, a2⟩ := (Submonoid.mem_units_iff _ _).1 h1
  obtain ⟨c1, c2⟩ := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨a1, a2, Submonoid.mem_centralizer_iff.1 c1, Submonoid.mem_centralizer_iff.1 c2⟩

theorem group_membership_from_intertwining_and_commuting {L : structure_alt_jac n} {K : Type} [Field K] (g : GL (Fin n) K) (a1 : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L (g : sq_matrix n K))
    (a2 : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L ((g⁻¹ : GL (Fin n) K) : sq_matrix n K)) (c1 : ∀ T ∈ exists_commute L K, T * (g : sq_matrix n K) = g * T)
    (c2 : ∀ T ∈ exists_commute L K, T * ((g⁻¹ : GL (Fin n) K) : sq_matrix n K) = (g⁻¹ : GL (Fin n) K) * T) : g ∈ G L K :=
  Subgroup.mem_inf.2 ⟨(Submonoid.mem_units_iff _ _).2 ⟨a1, a2⟩,
    (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.mem_centralizer_iff.2 c1, Submonoid.mem_centralizer_iff.2 c2⟩⟩
end h_section_21

section group_hom_via_ext
variable {D D₁ : data_bundle_almost_complex_lattice_automorphic} {F : vector_field_and_frame_conditions} {ε : sq_matrix D.n ℂ} {q : ℕ} (b : transfer_data_structure_weight_decomposition_proximity D D₁ F ε q)

theorem ext_commutes_with_map {K : Type} [Field K] (κ : K →+* ℂ) (k : sq_matrix D.n K) : (b.ext K k).map κ = b.ext ℂ (k.map κ) := by
  ext p r
  simp only [transfer_data_structure_weight_decomposition_proximity.ext, Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, matrix_int_cast, map_sum, map_mul, map_intCast]

theorem commutes_with_map_weight_decomposition_proximity {K : Type} [Field K] (κ : K →+* ℂ) {a c : Type} (A : Matrix a c ℤ) : (matrix_int_cast K A).map κ = matrix_int_cast ℂ A := by
  ext; simp [matrix_int_cast]

theorem ext_of_one_is_one (K : Type) [Field K] : b.ext K 1 = 1 := by
  unfold transfer_data_structure_weight_decomposition_proximity.ext
  simp only [Matrix.mul_one]
  exact sum_O_mul_X_eq_one_field b K

variable (hε : ε ∈ exists_commute D.L ℂ) (K : Type) [Field K] (κ : K →+* ℂ)
include hε κ

theorem ext_mul_is_ext_of_mul {k k' : sq_matrix D.n K} (hk : ∀ T ∈ exists_commute D.L K, T * k = k * T) (hk' : ∀ T ∈ exists_commute D.L K, T * k' = k' * T) :
    b.ext K k * b.ext K k' = b.ext K (k * k') := by
  have c1 := commuting_pushes_to_complex D.L K κ hk
  have c2 := commuting_pushes_to_complex D.L K κ hk'
  have abs_le_one_cases : ∀ T ∈ exists_commute D.L ℂ, (k.map κ * k'.map κ) * T = T * (k.map κ * k'.map κ) := fun T hT => by
    rw [mul_assoc, c2 T hT, ← mul_assoc, c1 T hT, mul_assoc]
  refine Matrix.map_injective κ.injective ?_
  simp only [Matrix.map_mul (f := κ), ext_commutes_with_map]
  rw [central_element_ext_equals_decomposition b hε _ c1, central_element_ext_equals_decomposition b hε _ c2, central_element_ext_equals_decomposition b hε _ abs_le_one_cases,
    product_of_sectional_maps_multiplicative b hε _ _ (fun σ _ => c2 _ ((epsilon_in_L_implies_J_property b hε).iterated_power_tower_bounded_height_finiteness σ).g)]

theorem ext_preserves_intertwining {k : sq_matrix D.n K} (hk : ∀ T ∈ exists_commute D.L K, T * k = k * T) (hH : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure D.L k) :
    almost_complex_lattice_automorphic.L.parabolic_automorphism_structure D₁.L (b.ext K k) :=
  intertwining_lifts_via_complex_embedding κ (fun y => by
    have c1 := commuting_pushes_to_complex D.L K κ hk
    rw [ext_commutes_with_map, central_element_ext_equals_decomposition b hε _ c1]
    exact sectional_map_intertwines_ad b hε _ (fun σ _ => c1 _ ((epsilon_in_L_implies_J_property b hε).iterated_power_tower_bounded_height_finiteness σ).g) (fun σ _ => intertwining_maps_to_complex κ hH) y)

theorem ext_commutes_with_larger_commutant {k : sq_matrix D.n K} (hk : ∀ T ∈ exists_commute D.L K, T * k = k * T) :
    ∀ T ∈ exists_commute D₁.L K, T * b.ext K k = b.ext K k * T :=
  commuting_lifts_to_complex κ (fun T hT => by
    rw [ext_commutes_with_map, central_element_ext_equals_decomposition b hε _ (commuting_pushes_to_complex D.L K κ hk)]
    exact central_element_commutes_decomposition b hε _ hT)

theorem ext_mul_inclusion_identity {k : sq_matrix D.n K} (hk : ∀ T ∈ exists_commute D.L K, T * k = k * T) :
    b.ext K k * matrix_int_cast K b.ι = matrix_int_cast K b.ι * k := by
  refine Matrix.map_injective κ.injective ?_
  simp only [Matrix.map_mul (f := κ), ext_commutes_with_map, commutes_with_map_weight_decomposition_proximity]
  rw [central_element_ext_equals_decomposition b hε _ (commuting_pushes_to_complex D.L K κ hk)]
  exact constant_map_commutes_with_embedding b hε _ (commuting_pushes_to_complex D.L K κ hk)

theorem ext_and_J_prime_commutation {k : sq_matrix D.n K} (hk : ∀ T ∈ exists_commute D.L K, T * k = k * T) (σ : ℂ ≃+* ℂ) :
    b.J'.map σ * (b.ext K k).map κ = k.map κ * b.J'.map σ := by
  have c1 := commuting_pushes_to_complex D.L K κ hk
  rw [ext_commutes_with_map, central_element_ext_equals_decomposition b hε _ c1]
  obtain ⟨τ₀, -, -, e⟩ := exists_tau0_J'_map_decomposition_identity b hε (fun _ => k.map κ) (fun σ _ => c1 _ ((epsilon_in_L_implies_J_property b hε).iterated_power_tower_bounded_height_finiteness σ).g) σ
  exact e

def group_hom_via_ext : G D.L K →* G D₁.L K where
  toFun k := ⟨⟨b.ext K k.1.1, b.ext K (k⁻¹).1.1,
      by
        have e : k.1.1 * (k⁻¹).1.1 = 1 := k.1.mul_inv
        rw [ext_mul_is_ext_of_mul b hε K κ (group_element_satisfies_intertwining_and_commuting k.2).2.2.1 (group_element_satisfies_intertwining_and_commuting k⁻¹.2).2.2.1, e, ext_of_one_is_one],
      by
        have e : (k⁻¹).1.1 * k.1.1 = 1 := k.1.inv_mul
        rw [ext_mul_is_ext_of_mul b hε K κ (group_element_satisfies_intertwining_and_commuting k⁻¹.2).2.2.1 (group_element_satisfies_intertwining_and_commuting k.2).2.2.1, e, ext_of_one_is_one]⟩,
    group_membership_from_intertwining_and_commuting _ (ext_preserves_intertwining b hε K κ (group_element_satisfies_intertwining_and_commuting k.2).2.2.1 (group_element_satisfies_intertwining_and_commuting k.2).1)
      (ext_preserves_intertwining b hε K κ (group_element_satisfies_intertwining_and_commuting k⁻¹.2).2.2.1 (group_element_satisfies_intertwining_and_commuting k⁻¹.2).1)
      (ext_commutes_with_larger_commutant b hε K κ (group_element_satisfies_intertwining_and_commuting k.2).2.2.1) (ext_commutes_with_larger_commutant b hε K κ (group_element_satisfies_intertwining_and_commuting k⁻¹.2).2.2.1)⟩
  map_one' := Subtype.ext (Units.ext (ext_of_one_is_one b K))
  map_mul' k k' := Subtype.ext (Units.ext (ext_mul_is_ext_of_mul b hε K κ (group_element_satisfies_intertwining_and_commuting k.2).2.2.1 (group_element_satisfies_intertwining_and_commuting k'.2).2.2.1).symm)

theorem exists_hom_commuting_with_intertwiner : ∃ Φ : G D.L K →* G D₁.L K, ∀ k, (Φ k).1.1 = b.ext K k.1.1 ∧
    (Φ k).1.1 * matrix_int_cast K b.ι = matrix_int_cast K b.ι * k.1.1 ∧
      ∀ σ : ℂ ≃+* ℂ, b.J'.map σ * (Φ k).1.1.map κ = k.1.1.map κ * b.J'.map σ :=
  ⟨group_hom_via_ext b hε K κ, fun k => ⟨rfl, ext_mul_inclusion_identity b hε K κ (group_element_satisfies_intertwining_and_commuting k.2).2.2.1,
    fun σ => ext_and_J_prime_commutation b hε K κ (group_element_satisfies_intertwining_and_commuting k.2).2.2.1 σ⟩⟩
end group_hom_via_ext

section section_name_83
variable {D D₁ : data_bundle_almost_complex_lattice_automorphic} {F : vector_field_and_frame_conditions} {ε : sq_matrix D.n ℂ} {q : ℕ} (b : transfer_data_structure_weight_decomposition_proximity D D₁ F ε q) (hε : ε ∈ exists_commute D.L ℂ)
include hε

theorem intertwining_lift_under_field_automorphism (σ : ℂ ≃+* ℂ) (k : GL (Fin D₁.n) ℂ) (hk : k ∈ G D₁.L ℂ) : ∃ k₀ ∈ G D.L ℂ,
    b.J'.map σ * k.1 = k₀.1 * b.J'.map σ ∧ k₀.1 * (1 - ε.map σ) = 1 - ε.map σ := by
  have h := (epsilon_in_L_implies_J_property b hε).iterated_power_tower_bounded_height_finiteness σ
  obtain ⟨a1, a2, c1, c2⟩ := group_element_satisfies_intertwining_and_commuting hk
  have build_W_prime_M_F_from_E : (k : sq_matrix D₁.n ℂ) * (b.J.map σ * b.J'.map σ) = (b.J.map σ * b.J'.map σ) * (k : sq_matrix D₁.n ℂ) :=
    (c1 _ h.d).symm
  have hkP' : ((k⁻¹ : GL (Fin D₁.n) ℂ) : sq_matrix D₁.n ℂ) * (b.J.map σ * b.J'.map σ) =
      (b.J.map σ * b.J'.map σ) * ((k⁻¹ : GL (Fin D₁.n) ℂ) : sq_matrix D₁.n ℂ) := (c2 _ h.d).symm
  let k₀ : GL (Fin D.n) ℂ := ⟨modified_projection (b.J.map σ) (b.J'.map σ) (ε.map σ) (k : sq_matrix D₁.n ℂ),
    modified_projection (b.J.map σ) (b.J'.map σ) (ε.map σ) ((k⁻¹ : GL (Fin D₁.n) ℂ) : sq_matrix D₁.n ℂ),
    by rw [modified_projection_multiplicative h build_W_prime_M_F_from_E, k.mul_inv, modified_projection_preserves_identity h],
    by rw [modified_projection_multiplicative h hkP', k.inv_mul, modified_projection_preserves_identity h]⟩
  refine ⟨k₀, group_membership_from_intertwining_and_commuting _ (fun a => modified_projection_intertwines_ad h build_W_prime_M_F_from_E a1 a) (fun a => modified_projection_intertwines_ad h hkP' a2 a)
    (fun T hT => modified_projection_commutes_with_ad h D.mem D₁.mem hT) (fun T hT => modified_projection_commutes_with_ad h D.mem D₁.mem hT), modified_projection_right_inverse h build_W_prime_M_F_from_E, modified_projection_fixes_complement h⟩
end section_name_83

section fixed_by_all_automorphisms_implies_rational
open IntermediateField

theorem extend_adjoin_equiv_to_complex {A : Type} [Field A] [Algebra A ℂ] {t : Set ℂ} (ht : IsTranscendenceBasis A ((↑) : t → ℂ))
    (e : Algebra.adjoin A (Set.range ((↑) : t → ℂ)) ≃+* Algebra.adjoin A (Set.range ((↑) : t → ℂ))) :
    ∃ σ : ℂ ≃+* ℂ, ∀ s, σ (algebraMap _ ℂ s) = algebraMap _ ℂ (e s) := by
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : t → ℂ) ht
  exact ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, fun s => IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e s⟩

theorem extend_base_field_automorphism {A : Type} [Field A] [Algebra A ℂ] {t : Set ℂ} (ht : IsTranscendenceBasis A ((↑) : t → ℂ))
    (α : A ≃+* A) : ∃ σ : ℂ ≃+* ℂ, ∀ a : A, σ (algebraMap A ℂ a) = algebraMap A ℂ (α a) := by
  let e := (ht.1.aevalEquiv.symm.toRingEquiv.trans (MvPolynomial.mapEquiv (↥t) α)).trans ht.1.aevalEquiv.toRingEquiv
  obtain ⟨σ, hσ⟩ := extend_adjoin_equiv_to_complex ht e
  refine ⟨σ, fun a => ?_⟩
  have h1 := hσ (algebraMap A _ a)
  have e1 : e (algebraMap A _ a) = algebraMap A _ (α a) := by
    simp only [e, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes,
      MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    try rfl
  rw [e1, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h1
  exact h1

theorem mv_polynomial_shift_automorphism {ι : Type} (A : Type) [CommRing A] (i₀ : ι) :
    ∃ φ : MvPolynomial ι A ≃ₐ[A] MvPolynomial ι A, φ (MvPolynomial.X i₀) = MvPolynomial.X i₀ + 1 := by
  classical
  let f : ι → MvPolynomial ι A := fun i => MvPolynomial.X i + if i = i₀ then 1 else 0
  let g : ι → MvPolynomial ι A := fun i => MvPolynomial.X i - if i = i₀ then 1 else 0
  refine ⟨AlgEquiv.ofAlgHom (MvPolynomial.aeval f) (MvPolynomial.aeval g) ?_ ?_, ?_⟩
  · apply MvPolynomial.algHom_ext; intro i
    by_cases h : i = i₀ <;> simp [f, g, h]
  · apply MvPolynomial.algHom_ext; intro i
    by_cases h : i = i₀ <;> simp [f, g, h]
  · simp [f]

theorem automorphism_shifting_transcendence_element {A : Type} [Field A] [Algebra A ℂ] {t : Set ℂ} (ht : IsTranscendenceBasis A ((↑) : t → ℂ))
    {z : ℂ} (hz : z ∈ t) : ∃ σ : ℂ ≃+* ℂ, σ z = z + 1 := by
  obtain ⟨φ, hφ⟩ := mv_polynomial_shift_automorphism (ι := t) A ⟨z, hz⟩
  let e := (ht.1.aevalEquiv.symm.toRingEquiv.trans φ.toRingEquiv).trans ht.1.aevalEquiv.toRingEquiv
  obtain ⟨σ, hσ⟩ := extend_adjoin_equiv_to_complex ht e
  refine ⟨σ, ?_⟩
  have hX : algebraMap _ ℂ (ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩)) = z := by
    rw [ht.1.algebraMap_aevalEquiv, MvPolynomial.aeval_X]
  have h1 := hσ (ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩))
  have e1 : e (ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩)) = ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩ + 1) := by
    simp only [e, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.symm_apply_apply, hφ]
  rw [e1, hX] at h1
  simpa only [map_add, map_one, hX] using h1

theorem nonfixed_automorphism_algebraic_closure {z : ℂ} (hz : IsAlgebraic ℚ z) (hr : ∀ r : ℚ, (r : ℂ) ≠ z) :
    ∃ α : algebraicClosure ℚ ℂ ≃+* algebraicClosure ℚ ℂ,
      α ⟨z, mem_algebraicClosure_iff.2 hz⟩ ≠ ⟨z, mem_algebraicClosure_iff.2 hz⟩ := by
  classical
  set A := algebraicClosure ℚ ℂ
  set a : A := ⟨z, mem_algebraicClosure_iff.2 hz⟩
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have circle_integrable : IsIntegral ℚ z := hz.isIntegral
  have hm : minpoly ℚ a = minpoly ℚ z :=
    (minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ A ℂ) (algebraMap A ℂ).injective a).symm
  have total_coeff_degree : 2 ≤ (minpoly ℚ z).natDegree := by
    have h1 := minpoly.natDegree_pos circle_integrable
    have h2 : (minpoly ℚ z).natDegree ≠ 1 := fun h => by
      obtain ⟨r, hr'⟩ := minpoly.natDegree_eq_one_iff.1 h
      exact hr r (by rw [← hr']; simp)
    omega
  have hsep : (minpoly ℚ z).Separable := (minpoly.irreducible circle_integrable).separable
  have h_splits_2 : ((minpoly ℚ z).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hcard := Polynomial.card_rootSet_eq_natDegree (K := ℂ) hsep h_splits_2
  have hz_span : z ∈ (minpoly ℚ z).rootSet ℂ := by
    rw [Polynomial.mem_rootSet]; exact ⟨minpoly.ne_zero circle_integrable, minpoly.aeval ℚ z⟩
  obtain ⟨⟨z', hz'⟩, kernel_nonzero⟩ := Fintype.exists_ne_of_one_lt_card
    (by convert (show 1 < Fintype.card ↥((minpoly ℚ z).rootSet ℂ) by rw [hcard]; omega))
    (⟨z, hz_span⟩ : ↥((minpoly ℚ z).rootSet ℂ))
  have hne' : z' ≠ z := fun h => kernel_nonzero (Subtype.ext h)
  rw [Polynomial.mem_rootSet] at hz'
  have is_algebraic_z_prime : IsAlgebraic ℚ z' := ⟨minpoly ℚ z, hz'.1, hz'.2⟩
  set a' : A := ⟨z', mem_algebraicClosure_iff.2 is_algebraic_z_prime⟩
  have a_prime_root : a' ∈ (minpoly ℚ a).aroots A := by
    rw [hm, Polynomial.mem_aroots]
    refine ⟨hz'.1, ?_⟩
    apply (algebraMap A ℂ).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact hz'.2
  let ϕ : ℚ⟮a⟯ →ₐ[ℚ] A := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨a', a_prime_root⟩
  let ψ : A →ₐ[ℚ] A := ϕ.liftNormal A
  have hψ : ψ a = a' := by
    have h1 := AlgHom.liftNormal_commutes ϕ A (AdjoinSimple.gen ℚ a)
    rw [AdjoinSimple.algebraMap_gen, algHomAdjoinIntegralEquiv_symm_apply_gen] at h1
    exact h1
  have hbij : Function.Bijective ψ := Algebra.IsAlgebraic.algHom_bijective ψ
  refine ⟨(AlgEquiv.ofBijective ψ hbij).toRingEquiv, ?_⟩
  show ψ a ≠ a
  rw [hψ]
  intro h
  exact hne' (congrArg Subtype.val h)

theorem fixed_by_all_automorphisms_implies_rational (z : ℂ) (hz : ∀ τ : ℂ ≃+* ℂ, τ z = z) : ∃ r : ℚ, (r : ℂ) = z := by
  by_contra hr
  push_neg at hr
  by_cases halg : IsAlgebraic ℚ z
  · obtain ⟨α, hα⟩ := nonfixed_automorphism_algebraic_closure halg hr
    obtain ⟨t, ht⟩ := exists_isTranscendenceBasis (algebraicClosure ℚ ℂ) ℂ
    obtain ⟨σ, hσ⟩ := extend_base_field_automorphism ht α
    have h1 := hσ ⟨z, mem_algebraicClosure_iff.2 halg⟩
    have e0 : algebraMap (algebraicClosure ℚ ℂ) ℂ ⟨z, mem_algebraicClosure_iff.2 halg⟩ = z := rfl
    rw [e0, hz] at h1
    exact hα (Subtype.ext h1.symm)
  · have hT : Transcendental (algebraicClosure ℚ ℂ) z := Transcendental.algebraicClosure halg
    have hs : AlgebraicIndepOn (algebraicClosure ℚ ℂ) id ({z} : Set ℂ) :=
      (algebraicIndependent_singleton_iff (R := algebraicClosure ℚ ℂ)
        (x := fun i : ({z} : Set ℂ) => id (i : ℂ)) ⟨z, rfl⟩).2 hT
    obtain ⟨t, hzt, ht⟩ := exists_isTranscendenceBasis_superset hs
    obtain ⟨σ, hσ⟩ := automorphism_shifting_transcendence_element ht (hzt rfl)
    rw [hz] at hσ
    have h1 : (1 : ℂ) = 0 := by linear_combination -hσ
    exact one_ne_zero h1
end fixed_by_all_automorphisms_implies_rational

section section_anonymous
variable {D D₁ : data_bundle_almost_complex_lattice_automorphic} {F : vector_field_and_frame_conditions} {ε : sq_matrix D.n ℂ} {q : ℕ} (b : transfer_data_structure_weight_decomposition_proximity D D₁ F ε q)

noncomputable def choose_special_element_weight_decomposition_proximity (ρ : ℂ ≃+* ℂ) : ℂ ≃+* ℂ := Classical.choose (exists_unique_tau0_with_idempotent_properties b ρ)

theorem choose_special_element_properties (ρ : ℂ ≃+* ℂ) : choose_special_element_weight_decomposition_proximity b ρ ∈ b.s ∧ is_vanishing_on_set F ρ (choose_special_element_weight_decomposition_proximity b ρ) ∧ ∀ t ∈ b.s, is_vanishing_on_set F ρ t → t = choose_special_element_weight_decomposition_proximity b ρ :=
  have h := Classical.choose_spec (exists_unique_tau0_with_idempotent_properties b ρ)
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem sum_over_b_s_invariant_under_automorphism (M : sq_matrix D₁.n ℂ) (hM : matrix_entries_in_field_weight_decomposition_proximity F M) (τ : ℂ ≃+* ℂ) :
    (∑ σ ∈ b.s, M.map σ).map τ = ∑ σ ∈ b.s, M.map σ := by
  have e1 : (∑ σ ∈ b.s, M.map σ).map τ = ∑ σ ∈ b.s, M.map (σ.trans τ) := by
    ext p r; simp [Matrix.sum_apply, map_sum]
  rw [e1]
  refine Finset.sum_nbij' (fun σ => choose_special_element_weight_decomposition_proximity b (σ.trans τ)) (fun σ => choose_special_element_weight_decomposition_proximity b (σ.trans τ.symm))
    (fun σ _ => (choose_special_element_properties b _).1) (fun σ _ => (choose_special_element_properties b _).1) ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨-, ha, -⟩ := choose_special_element_properties b (σ.trans τ)
    obtain ⟨-, -, hu⟩ := choose_special_element_properties b ((choose_special_element_weight_decomposition_proximity b (σ.trans τ)).trans τ.symm)
    exact (hu σ hσ fun z hz => by simp only [RingEquiv.trans_apply]; rw [← ha z hz]; simp).symm
  · intro σ hσ
    obtain ⟨-, ha, -⟩ := choose_special_element_properties b (σ.trans τ.symm)
    obtain ⟨-, -, hu⟩ := choose_special_element_properties b ((choose_special_element_weight_decomposition_proximity b (σ.trans τ.symm)).trans τ)
    exact (hu σ hσ fun z hz => by simp only [RingEquiv.trans_apply]; rw [← ha z hz]; simp).symm
  · intro σ _
    obtain ⟨-, ha, -⟩ := choose_special_element_properties b (σ.trans τ)
    ext p r
    exact ha _ (hM p r)

theorem conjugate_preserves_property_F {A₀ : sq_matrix D.n ℂ} (hA : matrix_entries_in_field_weight_decomposition_proximity F A₀) : matrix_entries_in_field_weight_decomposition_proximity F (b.J * A₀ * b.J') := fun i j => by
  simp only [Matrix.mul_apply]
  exact IntermediateField.sum_mem _ fun r _ => IntermediateField.mul_mem _
    (IntermediateField.sum_mem _ fun t _ => IntermediateField.mul_mem _ (b.rat.1 i t) (hA t r)) (b.rat.2.1 r j)

theorem averaging_formula_via_conjugation (A₀ : sq_matrix D.n ℂ) : idempotent_decomposition_weight_decomposition_proximity b (fun σ => A₀.map σ) = ∑ σ ∈ b.s, (b.J * A₀ * b.J').map σ := by
  unfold idempotent_decomposition_weight_decomposition_proximity; simp only [matrix_map_mul_ring_equiv]

theorem averaging_identity_matrix : idempotent_decomposition_weight_decomposition_proximity b (fun _ => 1) = 1 := by
  unfold idempotent_decomposition_weight_decomposition_proximity
  rw [← b.rat.2.2.2.2.2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.mul_one, matrix_map_mul_ring_equiv]

theorem automorphism_invariant_matrix_is_rational {n : ℕ} (Y : sq_matrix n ℂ) (hY : ∀ τ : ℂ ≃+* ℂ, Y.map τ = Y) :
    ∃ frobenius_map_matrix : sq_matrix n ℚ, frobenius_map_matrix.map (Rat.cast : ℚ → ℂ) = Y := by
  choose f hf using fun p r => fixed_by_all_automorphisms_implies_rational (Y p r) (fun τ => congrFun (congrFun (hY τ) p) r)
  exact ⟨Matrix.of f, by ext p r; exact hf p r⟩

variable (hε : ε ∈ exists_commute D.L ℂ)
include hε

theorem exists_conjugate_in_group (A₀ : GL (Fin D.n) ℂ) (hA₀ : A₀ ∈ G D.L ℂ) (hF : matrix_entries_in_field_weight_decomposition_proximity F A₀.1) : ∃ A, b.p_adic_field_data A A₀.1 := by
  obtain ⟨a1, a2, c1, c2⟩ := group_element_satisfies_intertwining_and_commuting hA₀
  set kf : (ℂ ≃+* ℂ) → sq_matrix D.n ℂ := fun σ => A₀.1.map σ with hkf
  set kf' : (ℂ ≃+* ℂ) → sq_matrix D.n ℂ := fun σ => (A₀⁻¹ : GL (Fin D.n) ℂ).1.map σ with kf_involution_def
  have hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ := fun σ _ => by
    have := congrArg (fun M => M.map σ) (c1 ε hε)
    simp only [matrix_map_mul_ring_equiv] at this
    exact this.symm
  have hk' : ∀ σ ∈ b.s, kf' σ * ε.map σ = ε.map σ * kf' σ := fun σ _ => by
    have := congrArg (fun M => M.map σ) (c2 ε hε)
    simp only [matrix_map_mul_ring_equiv] at this
    exact this.symm
  have hH : ∀ σ ∈ b.s, ∀ a, kf σ * ad D.L ℂ a = ad D.L ℂ (kf σ *ᵥ a) * kf σ := fun σ _ =>
    intertwining_maps_to_complex (σ : ℂ →+* ℂ) a1
  have hY : ∀ τ : ℂ ≃+* ℂ, (idempotent_decomposition_weight_decomposition_proximity b kf).map τ = idempotent_decomposition_weight_decomposition_proximity b kf := fun τ => by
    rw [hkf, averaging_formula_via_conjugation]; exact sum_over_b_s_invariant_under_automorphism b _ (conjugate_preserves_property_F b hF) τ
  obtain ⟨frobenius_map_matrix, frobenius_power_eq⟩ := automorphism_invariant_matrix_is_rational _ hY
  have h_suppm_lt_q_prime : frobenius_map_matrix.map (Rat.castHom ℂ) = idempotent_decomposition_weight_decomposition_proximity b kf := frobenius_power_eq
  have h_le_y_prime : idempotent_decomposition_weight_decomposition_proximity b kf * idempotent_decomposition_weight_decomposition_proximity b kf' = 1 := by
    rw [product_of_sectional_maps_multiplicative b hε kf kf' hk']
    have e : (fun σ => kf σ * kf' σ) = fun _ => (1 : sq_matrix D.n ℂ) := by
      funext σ
      rw [hkf, kf_involution_def]
      simp only
      rw [← matrix_map_mul_ring_equiv, show (A₀ : sq_matrix D.n ℂ) * (A₀⁻¹ : GL (Fin D.n) ℂ) = 1 from A₀.mul_inv]
      ext i j; simp [Matrix.one_apply]
    rw [e, averaging_identity_matrix]
  have differentiability_of_matrix_determinant : IsUnit frobenius_map_matrix.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have h1 := congrArg Matrix.det h_le_y_prime
    have hd : (frobenius_map_matrix.map (Rat.castHom ℂ)).det = (Rat.castHom ℂ) frobenius_map_matrix.det := (RingHom.map_det (Rat.castHom ℂ) frobenius_map_matrix).symm
    rw [Matrix.det_mul, Matrix.det_one, ← h_suppm_lt_q_prime, hd, h0, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  have h_log_height_bound_5 : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure D₁.L frobenius_map_matrix := intertwining_lifts_via_complex_embedding (Rat.castHom ℂ) (fun y => by
    rw [h_suppm_lt_q_prime]; exact sectional_map_intertwines_ad b hε kf hk hH y)
  have center_eq_comap : ∀ T ∈ exists_commute D₁.L ℚ, T * frobenius_map_matrix = frobenius_map_matrix * T := commuting_lifts_to_complex (Rat.castHom ℂ) (fun T hT => by
    rw [h_suppm_lt_q_prime]; exact central_element_commutes_decomposition b hε kf hT)
  refine ⟨Matrix.nonsingInvUnit frobenius_map_matrix differentiability_of_matrix_determinant, group_membership_from_intertwining_and_commuting _ h_log_height_bound_5 (almost_complex_lattice_automorphic.L.parabolic_automorphism_structure.action_preserves_membership h_log_height_bound_5 (Matrix.mul_nonsing_inv frobenius_map_matrix differentiability_of_matrix_determinant)) center_eq_comap
    (fun T hT => ?_), ?_⟩
  · show T * frobenius_map_matrix⁻¹ = frobenius_map_matrix⁻¹ * T
    calc T * frobenius_map_matrix⁻¹ = frobenius_map_matrix⁻¹ * (frobenius_map_matrix * T) * frobenius_map_matrix⁻¹ := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ differentiability_of_matrix_determinant, one_mul]
      _ = frobenius_map_matrix⁻¹ * (T * frobenius_map_matrix) * frobenius_map_matrix⁻¹ := by rw [center_eq_comap T   hT]
      _ = frobenius_map_matrix⁻¹ * T := by rw [mul_assoc, mul_assoc,               Matrix.mul_nonsing_inv _ differentiability_of_matrix_determinant, mul_one]
  · show b.J' * frobenius_map_matrix.map (Rat.cast : ℚ → ℂ) = A₀.1 * b.J'
    rw [frobenius_power_eq]
    obtain ⟨τ₀, -, ha, e⟩ := exists_tau0_J'_map_decomposition_identity b hε kf hk (RingEquiv.refl ℂ)
    have e1 : b.J'.map (RingEquiv.refl ℂ) = b.J' := by ext; simp
    have e2 : kf τ₀ = A₀.1 := by ext i j; exact (ha _ (hF i j)).symm
    rw [e1, e2] at e
    exact e
end section_anonymous

theorem almost_finite_zeros_condition_holds : algebra_extension_step := by
  unfold algebra_extension_step uniform_bound_with_transfer
  intro D D₁ F ε q b hε
  exact ⟨fun K _ κ => exists_hom_commuting_with_intertwiner b hε K κ, fun A₀ hA₀ hF => exists_conjugate_in_group b hε A₀ hA₀ hF,
    fun σ k hk => intertwining_lift_under_field_automorphism b hε σ k hk⟩

end almost_complex_lattice_automorphic.weight_decomposition_proximity
