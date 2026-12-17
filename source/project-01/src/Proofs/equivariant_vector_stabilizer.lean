import Proofs.lattice_matrix_transfer

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.complex_analytic_structure
open Matrix

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem mod_reduction_mul (n : ℕ+) (a b : Matrix ι ι modular_family_torsion) : decode_index n (a * b) = decode_index n a * decode_index n b :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp modular_family_torsion.subtype)

def lattice_reindexing_linear_maps (L : graded_system Γ ι) (c : Γ →* Γ) (n : ℕ+) : AddSubgroup (ι ⊕ ι → ZMod n) where
  carrier := {v | (∀ i, v (Sum.inl i) = v (Sum.inr i)) ∧
    ∀ s, decode_index n (L.ρ (c s)) *ᵥ (v ∘ Sum.inl) = decode_index n (L.ρ s) *ᵥ (v ∘ Sum.inl)}
  zero_mem' := by
    refine ⟨fun _ => rfl, fun s => ?_⟩
    have e : ((0 : ι ⊕ ι → ZMod n) ∘ Sum.inl) = 0 := rfl
    rw [e, mulVec_zero, mulVec_zero]
  add_mem' {v w} ratio_le_sum_cross hw := by
    refine ⟨fun i => ?_, fun s => ?_⟩
    · simp [ratio_le_sum_cross.1 i, hw.1 i]
    · have e : (v + w) ∘ Sum.inl = v ∘ Sum.inl + w ∘ Sum.inl := rfl
      rw [e, mulVec_add, mulVec_add, ratio_le_sum_cross.2 s, hw.2 s]
  neg_mem' {v} ratio_le_sum_cross := by
    refine ⟨fun i => ?_, fun s => ?_⟩
    · simp [ratio_le_sum_cross.1 i]
    · have e : (-v) ∘ Sum.inl = -(v ∘ Sum.inl) := rfl
      rw [e, mulVec_neg, mulVec_neg, ratio_le_sum_cross.2 s]

theorem equivariant_vector_membership_iff (L : graded_system Γ ι) (c : Γ →* Γ) (n : ℕ+) (v : ι ⊕ ι → ZMod n) : v ∈ lattice_reindexing_linear_maps L c n ↔
    (∀ i, v (Sum.inl i) = v (Sum.inr i)) ∧
      ∀ s, decode_index n (L.ρ (c s)) *ᵥ (v ∘ Sum.inl) = decode_index n (L.ρ s) *ᵥ (v ∘ Sum.inl) := Iff.rfl

theorem stab_u (L : graded_system Γ ι) (c : Γ →* Γ) (n : ℕ+) : Stab (L.G_sum (L.d_minus c)) n (lattice_reindexing_linear_maps L c n) := by
  intro s v ratio_le_sum_cross
  rw [equivariant_vector_membership_iff] at ratio_le_sum_cross
  obtain ⟨h1, h2⟩ := ratio_le_sum_cross
  have ev : v ∘ Sum.inr = v ∘ Sum.inl := funext fun i => (h1 i).symm
  have hr : decode_index n ((L.G_sum (L.d_minus c)).ρ s) = fromBlocks (decode_index n (L.ρ s)) 0 0 (decode_index n (L.ρ (c s))) := by
    ext (a | a) (b | b) <;> rfl
  rw [hr, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add, ev, equivariant_vector_membership_iff]
  refine ⟨fun i => ?_, fun t => ?_⟩
  · simp only [Sum.elim_inl, Sum.elim_inr]
    rw [h2 s]
  · rw [Sum.elim_comp_inl]
    calc decode_index n (L.ρ (c t)) *ᵥ (decode_index n (L.ρ s) *ᵥ (v ∘ Sum.inl))
        = decode_index n (L.ρ (c t)) *ᵥ (decode_index n (L.ρ (c s)) *ᵥ (v ∘ Sum.inl)) := by rw [h2 s]
      _ = decode_index n (L.ρ (c (t * s))) *ᵥ (v ∘ Sum.inl) := by rw [mulVec_mulVec, ← mod_reduction_mul, map_mul, map_mul]
      _ = decode_index n (L.ρ (t * s)) *ᵥ (v ∘ Sum.inl) := h2 (t * s)
      _ = decode_index n (L.ρ t) *ᵥ (decode_index n (L.ρ s) *ᵥ (v ∘ Sum.inl)) := by rw [mulVec_mulVec, ← mod_reduction_mul, map_mul]

theorem exists_matrix_trace_equals_value (q : ι → ℤ) (k : ι) : ∃ x : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ,
    (∀ m, x *ᵥ m = (m (Sum.inl k) - m (Sum.inr k)) • Sum.elim q q) ∧
      ∑ i, x (Sum.inl i) (Sum.inl i) = q k := by
  refine ⟨of fun a b => Sum.elim q q a * Sum.elim (Pi.single k 1) (-Pi.single k 1) b, fun m => ?_, ?_⟩
  · funext a
    simp [mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply] <;> ring
  · simp [Pi.single_apply]

theorem block_matrix_trace_formula_equivariant_vector_stabilizer (A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) :
    (A * fromBlocks 1 0 0 0).trace = ∑ i, A (Sum.inl i) (Sum.inl i) := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem identity_block_in_hom (L : graded_system Γ ι) (c : Γ →* Γ) :
    (fromBlocks (1 : Matrix ι ι ℤ) 0 0 0) ∈ Hom (L.G_sum (L.d_minus c)) (L.G_sum (L.d_minus c)) ⊥ := by
  refine ⟨?_, fun s hs => ?_⟩
  · show integer_matrix_cocycle ℝ (fromBlocks (1 : Matrix ι ι ℤ) 0 0 0) * fromBlocks L.j 0 0 (-L.j) =
      fromBlocks L.j 0 0 (-L.j) * integer_matrix_cocycle ℝ (fromBlocks (1 : Matrix ι ι ℤ) 0 0 0)
    simp [integer_matrix_cocycle, fromBlocks_map, fromBlocks_multiply]
  · rw [Subgroup.mem_bot] at hs
    subst hs
    simp

theorem P_monotone_decreasing (L : graded_system Γ ι) (c : Γ →* Γ) (hj : L.j * L.j = -1) (y : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)
    (hy : y ∈ Hom (L.G_sum (L.d_minus c)) (L.G_sum (L.d_minus c)) ⊥) : ∑ i, y (Sum.inr i) (Sum.inl i) = 0 := by
  have hy1 : integer_matrix_cocycle ℝ y * fromBlocks L.j 0 0 (-L.j) = fromBlocks L.j 0 0 (-L.j) * integer_matrix_cocycle ℝ y := hy.1
  set C : Matrix ι ι ℝ := of fun i k => (y (Sum.inr i) (Sum.inl k) : ℝ) with h_c_def_3
  have hC : C * L.j = -(L.j * C) := by
    ext i k
    have := congrFun (congrFun hy1 (Sum.inr i)) (Sum.inl k)
    simp [mul_apply, Fintype.sum_sum_type, integer_matrix_cocycle] at this
    simp [C, mul_apply, this]
  have e1 : C.trace = (L.j * (C * L.j)).trace := by
    rw [hC, Matrix.mul_neg, ← Matrix.mul_assoc, hj, Matrix.neg_mul, Matrix.one_mul, neg_neg]
  have e2 : (L.j * (C * L.j)).trace = -C.trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hj, Matrix.mul_neg, Matrix.mul_one, Matrix.trace_neg]
  have h0 : C.trace = 0 := by linarith
  have : ((∑ i, y (Sum.inr i) (Sum.inl i) : ℤ) : ℝ) = 0 := by
    rw [← h0]; simp [C, Matrix.trace]
  exact_mod_cast this

end complex_torus_lattice.P.complex_analytic_structure

open complex_torus_lattice complex_torus_lattice.P.complex_analytic_structure Matrix in
theorem complex_torus_lattice.P.tor : complex_torus_lattice.dimension_one_membership := by
  intro Γ ι _ _ _ L c X hj hA n
  obtain ⟨N, valuation_bound_submodule, hNX, hN⟩ := hA n (lattice_reindexing_linear_maps L c n) (stab_u L c n)
  refine ⟨N, valuation_bound_submodule, hNX, fun p hp => ?_⟩
  obtain ⟨q, hq⟩ : ∃ q : ι → ℤ, ∀ i, ((q i : ℤ) : ZMod n) = p i :=
    ⟨fun i => (ZMod.intCast_surjective (p i)).choose, fun i => (ZMod.intCast_surjective (p i)).choose_spec⟩
  funext k
  obtain ⟨x, hx, hxd⟩ := exists_matrix_trace_equals_value q k
  have hkx : peirce_condition n (lattice_reindexing_linear_maps L c n) x := by
    intro m hm
    rw [equivariant_vector_membership_iff] at hm
    have main_conjunction_third_group_holds : ((m (Sum.inl k) - m (Sum.inr k) : ℤ) : ZMod n) = 0 := by
      have h := hm.1 k
      push_cast
      rw [h, sub_self]
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 main_conjunction_third_group_holds
    refine ⟨t • Sum.elim q q, ?_, ?_⟩
    · rw [equivariant_vector_membership_iff]
      refine ⟨fun i => by simp, fun s => ?_⟩
      have e : (fun i => (((t • Sum.elim q q) i : ℤ) : ZMod n)) ∘ Sum.inl = (t : ZMod n) • p := by
        funext i; simp [hq]
      rw [e, mulVec_smul, mulVec_smul, hp s]
    · rw [hx, ht]
      funext a
      simp [mul_assoc]
  obtain ⟨y, hy, aeval_eqns_zero, pred_trace⟩ := hN x hkx
  have h3 : (N : ℤ) * q k = ∑ i, y (Sum.inl i) (Sum.inl i) := by
    have h := pred_trace _ (identity_block_in_hom L c)
    rw [block_matrix_trace_formula_equivariant_vector_stabilizer] at h
    have e : ∀ i, (N • x - y) (Sum.inl i) (Sum.inl i) =
        (N : ℤ) * x (Sum.inl i) (Sum.inl i) - y (Sum.inl i) (Sum.inl i) := fun i => by
      rw [Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul]
    simp only [e, Finset.sum_sub_distrib] at h
    rw [← Finset.mul_sum, hxd] at h
    linarith
  have h1 : ∀ i, (y (Sum.inl i) (Sum.inl i) : ZMod n) = y (Sum.inr i) (Sum.inl i) := by
    intro i
    have e0 : (fun a => ((((n : ℕ) • Pi.single (Sum.inl i) (1 : ℤ) : ι ⊕ ι → ℤ) a : ℤ) : ZMod n)) = 0 := by
      funext a; simp
    obtain ⟨m', hm', integrality_result_2⟩ := aeval_eqns_zero _ (e0 ▸ (lattice_reindexing_linear_maps L c n).zero_mem)
    have hcol : ∀ a, y a (Sum.inl i) = m' a := by
      intro a
      have h := congrFun integrality_result_2 a
      rw [mulVec_smul, mulVec_single_one] at h
      simp only [Pi.smul_apply, Matrix.transpose_apply, nsmul_eq_mul] at h
      exact mul_left_cancel₀ (by positivity) h
    rw [equivariant_vector_membership_iff] at hm'
    have h := hm'.1 i
    rw [hcol, hcol]
    exact h
  show N • p k = 0
  rw [← hq k, nsmul_eq_mul]
  have h5 : (((N : ℤ) * q k : ℤ) : ZMod n) = 0 := by
    rw [h3, Int.cast_sum, Finset.sum_congr rfl (fun i _ => h1 i), ← Int.cast_sum, P_monotone_decreasing L c hj y hy, Int.cast_zero]
  simpa using h5
