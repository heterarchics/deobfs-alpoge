import Proofs.lattice_matrix_transfer

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.Sub
open Matrix
variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem comp {L L₁ : graded_system Γ ι} {T a : Matrix ι ι ℤ} (hT : T ∈ Hom L₁ L ⊤) (ha : a ∈ Hom L L₁ ⊤) :
    T * a ∈ Hom L L ⊤ := by
  refine ⟨?_, fun s _ => ?_⟩
  · rw [int_matrix_cast_mul, Matrix.mul_assoc, ha.1, ← Matrix.mul_assoc, hT.1, Matrix.mul_assoc]
  · rw [int_matrix_cast_mul, Matrix.mul_assoc, ha.2 s trivial, ← Matrix.mul_assoc, hT.2 s trivial, Matrix.mul_assoc]

theorem independent_family_Z {a a' : Matrix ι ι ℤ} {δ : ℕ} (hδ : 0 < δ) (h : a' * a = δ • 1) : a * a' = δ • 1 := by
  rw [← Nat.cast_smul_eq_nsmul ℤ] at h ⊢
  have hd : a.det ≠ 0 := by
    intro h0
    have e := congrArg Matrix.det h
    rw [det_mul, h0, mul_zero, det_smul, det_one, mul_one] at e
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hδ.ne') e.symm
  have hX : (a * a' - (δ : ℤ) • 1) * a = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
      sub_self]
  have h2 : a.det • (a * a' - (δ : ℤ) • 1) = 0 := by
    calc a.det • (a * a' - (δ : ℤ) • 1) = (a * a' - (δ : ℤ) • 1) * (a * a.adjugate) := by
          rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
      _ = 0 := by rw [← Matrix.mul_assoc, hX, Matrix.zero_mul]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left hd)

theorem subgroup_map {n : ℕ+} (u : Matrix ι ι ℤ) (m : ι → ℤ) :
    integer_matrix_cocycle (ZMod n) u *ᵥ (fun i => (m i : ZMod n)) = fun i => ((u *ᵥ m) i : ZMod n) := by
  funext i
  exact (RingHom.map_mulVec (Int.castRingHom (ZMod n)) u m i).symm

end complex_torus_lattice.P.Sub

open complex_torus_lattice complex_torus_lattice.P.Sub Matrix in
theorem complex_torus_lattice.P.sub_2 (restricted_product_implies_stabilizer_factorization : complex_torus_lattice.stabilizer_factorization) : complex_torus_lattice.subgroup_from_local_data := by
  intro Γ ι _ _ _ L X hX n H hH
  obtain ⟨L₁, T, hT, T', hT', h1, h2, h_apply_14⟩ := restricted_product_implies_stabilizer_factorization Γ ι L n H hH
  obtain ⟨a, ha, δ, h_delta_bound_15, hδ, a', h_idempotent_8⟩ := hX L₁ ⟨rfl, T, hT, n, n.pos, T', h1⟩ ⟨T', hT', n, n.pos, T, h2⟩
  haveI : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  have lift : ∀ (p : ι → ZMod n) i, ((((p i).val : ℤ)) : ZMod n) = p i := fun p i => by simp
  refine ⟨δ, T * a, comp hT ha, hδ, h_delta_bound_15, fun p => ?_, fun p hp => ?_⟩
  · have e := (h_apply_14 ((T * a) *ᵥ fun i => ((p i).val : ℤ))).2 ⟨a *ᵥ fun i => ((p i).val : ℤ), (mulVec_mulVec _ _ _).symm⟩
    rw [← subgroup_map] at e
    simpa only [lift] using e
  · obtain ⟨q0, zero_character_bounded_denominator⟩ := (h_apply_14 fun i => ((p i).val : ℤ)).1 (by simp only [lift]; exact hp)
    refine ⟨fun i => ((a' *ᵥ q0) i : ZMod n), ?_⟩
    have e : (T * a) *ᵥ (a' *ᵥ q0) = δ • fun i => ((p i).val : ℤ) := by
      rw [mulVec_mulVec, Matrix.mul_assoc, independent_family_Z hδ h_idempotent_8, zero_character_bounded_denominator, Matrix.mul_smul, Matrix.mul_one, smul_mulVec]
    rw [subgroup_map, e]
    funext i
    simp [lift]
