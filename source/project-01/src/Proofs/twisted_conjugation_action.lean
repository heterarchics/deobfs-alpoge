import Proofs.matrix_quadratic_forms
import Proofs.computable_fn_closure

namespace matrix_quadratic_forms_2

open Matrix

variable {κ G : Type} [Fintype κ] [DecidableEq κ] [Group G] {j : Matrix κ κ ℝ} {E E' : Matrix κ κ ℤ} {k n : ℕ}
  (ρ : G →* Matrix κ κ modular_ring_type) (χ : G →* modular_ring_type)

def group_action_on_matrices (s : G) : Matrix κ κ modular_ring_type →+ Matrix κ κ modular_ring_type :=
  .mk' (fun X => χ s • ((ρ s⁻¹)ᵀ * X * ρ s⁻¹)) fun X Y => by rw [mul_add, add_mul, smul_add]

theorem group_action_apply (s : G) (X : Matrix κ κ modular_ring_type) : group_action_on_matrices ρ χ s X = χ s • ((ρ s⁻¹)ᵀ * X * ρ s⁻¹) := rfl

theorem group_action_mul_matrix_quadratic_forms (s u : G) (X : Matrix κ κ modular_ring_type) :
    group_action_on_matrices ρ χ (s * u) X = group_action_on_matrices ρ χ s (group_action_on_matrices ρ χ u X) := by
  simp only [group_action_apply, _root_.mul_inv_rev, map_mul, transpose_mul, mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    mul_assoc]

theorem group_action_matrix_product (s : G) (X Y : Matrix κ κ modular_ring_type) :
    group_action_on_matrices ρ χ s (X * Y) = group_action_on_matrices ρ χ s X * (ρ s * Y * ρ s⁻¹) := by
  simp only [group_action_apply, Matrix.smul_mul, mul_assoc]
  rw [← mul_assoc (ρ s⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem group_action_transpose_product (s : G) (X Y : Matrix κ κ modular_ring_type) :
    group_action_on_matrices ρ χ s (Yᵀ * X) = (ρ s * Y * ρ s⁻¹)ᵀ * group_action_on_matrices ρ χ s X := by
  simp only [group_action_apply, Matrix.mul_smul, transpose_mul, mul_assoc]
  rw [← mul_assoc (ρ s)ᵀ, ← transpose_mul, ← map_mul, inv_mul_cancel, map_one, transpose_one, one_mul]

variable {ρ χ}

theorem equiv_iff_map_eq_action {s : G} :
    modular_polarization_relation (ρ s) (χ s) E E' ↔ E'.map (↑) = group_action_on_matrices ρ χ s (E.map (↑)) := by
  have cancel (a b : G) (h : a * b = 1) (X) : (ρ b)ᵀ * ((ρ a)ᵀ * X * ρ a) * ρ b = X := by
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, ← map_mul, h, map_one, transpose_one, one_mul, mul_one]
  rw [modular_polarization_relation, group_action_apply, ← Matrix.smul_mul, ← Matrix.mul_smul]
  exact ⟨fun h => by rw [← h, cancel _ _ (mul_inv_cancel s)], fun h => by rw [h, cancel _ _ (inv_mul_cancel s)]⟩

omit [DecidableEq κ] in
theorem int_matrix_map_mul_matrix_quadratic_forms_3 (X Y : Matrix κ κ ℤ) :
    (X * Y).map ((↑) : ℤ → modular_ring_type) = X.map ((↑) : ℤ → modular_ring_type) * Y.map ((↑) : ℤ → modular_ring_type) :=
  Matrix.map_mul (f := Int.castRingHom modular_ring_type)

theorem exists_ring_aut_conjugation (h : ∀ s a, intertwining_matrix j j a → ∃ a', intertwining_matrix j j a' ∧ galois_theta_compatibility (ρ s) (ρ s) a a') :
    ∃ α : G →* RingAut (integer_centralizer_subring j), ∀ s a, (α s a : Matrix κ κ ℤ).map (↑) =
      ρ s * (a : Matrix κ κ ℤ).map (↑) * ρ s⁻¹ := by
  let c : integer_centralizer_subring j →+* Matrix κ κ modular_ring_type := (Int.castRingHom modular_ring_type).mapMatrix.comp (integer_centralizer_subring j).subtype
  have inj : Function.Injective c := fun a b e => Subtype.ext (modular_ring_type.phi_component_injective e)
  have : ∀ s a, ∃ a', c a' = ρ s * c a * ρ s⁻¹ := fun s a => by
    obtain ⟨a', l, e⟩ := h s a (diag_iff_mem.2 a.2)
    refine ⟨⟨a', diag_iff_mem.1 l⟩, ?_⟩
    rw [show ρ s * c a = c ⟨a', diag_iff_mem.1 l⟩ * ρ s from e, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  choose f hf using this
  let _ : MulSemiringAction G (integer_centralizer_subring j) :=
    { smul := f
      one_smul a := inj ((hf 1 a).trans (by simp))
      mul_smul s u a := inj (show c (f _ _) = c (f s (f u a)) by simp [hf, mul_assoc])
      smul_zero s := inj ((hf s 0).trans (by simp))
      smul_add s a b := inj (show c (f _ _) = c (f s a + f s b) by simp [hf, mul_add, add_mul])
      smul_one s := inj ((hf s 1).trans (by simp [← map_mul]))
      smul_mul s a b := inj (show c (f _ _) = c (f s a * f s b) by
        simp only [hf, map_mul, mul_assoc]
        rw [← mul_assoc (ρ s⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]) }
  exact ⟨MulSemiringAction.toRingAut G _, hf⟩

theorem pos_def_det_nonzero (h : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) : E.det ≠ 0 := fun e => by
  have := h.det_pos
  rw [det_mul, ← Int.cast_det, e] at this
  simp at this

theorem polarization_condition_matrix_quadratic_forms_2.alt_preserves_relation (h : polarization_condition_matrix_quadratic_forms_2 j E k) {s : G} (alt : E'ᵀ = -E')
    (pos : (jᵀ * E'.map ((↑) : ℤ → ℝ)).PosDef) (e : modular_polarization_relation (ρ s) (χ s) E E') : polarization_condition_matrix_quadratic_forms_2 j E' k := by
  obtain ⟨D, hD⟩ := h.exponent
  let c := (Int.castRingHom modular_ring_type).mapMatrix (m := κ)
  have inv : χ s⁻¹ • (ρ s * c D * (ρ s)ᵀ) * c E' = k • 1 := by
    rw [← mul_one (c E'), ← map_one ρ, ← mul_inv_cancel s, map_mul, Matrix.smul_mul, mul_assoc, ← mul_assoc (c E'),
      ← mul_assoc (ρ s)ᵀ, ← mul_assoc (ρ s)ᵀ, show (ρ s)ᵀ * c E' * ρ s = χ s • c E from e, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul, mul_assoc, ← mul_assoc (c D), ← map_mul,
      hD, map_nsmul, map_one, smul_mul_assoc, mul_smul_comm, one_mul]
  generalize χ s⁻¹ • (ρ s * c D * (ρ s)ᵀ) = X at inv
  have adj : c (k • E'.adjugate) = E'.det • X := by
    rw [map_nsmul, ← one_mul (c _), ← smul_mul_assoc, ← inv, mul_assoc, ← map_mul, mul_adjugate, map_zsmul, map_one,
      mul_smul_comm, mul_one]
  choose Y hY using fun a b => modular_ring_type.dvd_eventually (x := E'.det) (y := (k • E'.adjugate) a b)
    ⟨X a b, (congrFun₂ adj a b).trans (zsmul_eq_mul _ _)⟩
  refine ⟨alt, pos, of Y, smul_right_injective _ (pos_def_det_nonzero pos) ?_⟩
  dsimp only
  rw [← smul_mul_assoc, show E'.det • of Y = k • E'.adjugate from (Matrix.ext hY).symm, smul_mul_assoc, adjugate_mul,
    smul_comm]

theorem polarization_condition_matrix_quadratic_forms_2.val_aeval_dvd (h : polarization_condition_matrix_quadratic_forms_2 j E k) (d : k ∣ n) : polarization_condition_matrix_quadratic_forms_2 j E n := by
  obtain ⟨D, hD⟩ := h.exponent
  obtain ⟨m, rfl⟩ := d
  exact ⟨h.1, h.2, m • D, by rw [smul_mul_assoc, hD, smul_smul, mul_comm]⟩

theorem trace_pairing_representative.val_aeval_dvd (h : trace_pairing_representative j k) (d : k ∣ n) : trace_pairing_representative j n := fun φ => by
  obtain ⟨m, rfl⟩ := d
  exact (h (m • φ)).imp fun b e a => (e a).trans (by simp [mul_assoc])

theorem polarization_condition_matrix_quadratic_forms_2.aut_trivial_under_conditions (h : polarization_condition_matrix_quadratic_forms_2 j E k) (k₀ : k ≠ 0) {α : RingAut (integer_centralizer_subring j)}
    (trace : ∀ a, (α a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace)
    (adjoint : ∀ a b : integer_centralizer_subring j, E * b = (a : Matrix κ κ ℤ)ᵀ * E → E * α b = (α a : Matrix κ κ ℤ)ᵀ * E)
    (trivial : ∀ a : integer_centralizer_subring j, (a : Matrix κ κ ℤ).map ((↑) : ℤ → ZMod 16) = (α a : Matrix κ κ ℤ).map (↑)) :
    α = 1 := by
  obtain ⟨D, hD⟩ := h.exponent
  have hD' : E * D = k • 1 := smul_right_injective _ (pos_def_det_nonzero h.positive) (by
    dsimp only
    rw [← mul_one (E * D), ← mul_smul_comm, smul_comm, ← mul_adjugate, mul_assoc, ← mul_assoc D, hD, smul_mul_assoc,
      one_mul, mul_smul_comm])
  refine RingEquiv.ext (isometry_fixed_point (n := 16) (M := integer_centralizer_subring j)
    (.mk' (fun a => .mk' (fun b => (D * (a : Matrix κ κ ℤ)ᵀ * E * b).trace) fun b c => by simp [mul_add])
      fun a b => by ext; simp [mul_add, add_mul]) (fun a b => h.trace_cyclic_E k₀ hD _ _)
    (fun a a₀ => h.trace_pos_E_conjugation k₀ hD a.2 fun e => a₀ (Subtype.ext e)) α.toAddMonoidHom (fun a b => ?_) (by decide)
    fun a => ?_)
  · have e : E * (D * (a : Matrix κ κ ℤ)ᵀ * E) = ((k • a : integer_centralizer_subring j) : Matrix κ κ ℤ)ᵀ * E := by
      rw [← mul_assoc, ← mul_assoc, hD', smul_mul_assoc, one_mul, AddSubgroupClass.coe_nsmul, transpose_smul]
    have q := congrArg (D * ·) (adjoint _ ⟨_, h.mem_under_E h (k • a).2 e⟩ e)
    rw [← mul_assoc, hD, smul_mul_assoc, one_mul, map_nsmul, AddSubgroupClass.coe_nsmul (α a), transpose_smul,
      smul_mul_assoc, mul_smul_comm, ← mul_assoc] at q
    have := trace (⟨_, h.mem_under_E h (k • a).2 e⟩ * b)
    rwa [map_mul, Subring.coe_mul, show (α _).1 = _ from Matrix.ext fun x y =>
      nsmul_right_injective k₀ (congrFun₂ q x y)] at this
  · choose Y hY using fun x y => (ZMod.intCast_eq_intCast_iff_dvd_sub (a.1 x y) ((α a).1 x y) 16).1
      (congrFun₂ (trivial a) x y)
    have e : (16 : ℕ) • of Y = (α a - a : integer_centralizer_subring j) := Matrix.ext fun x y => (nsmul_eq_mul _ _).trans (hY x y).symm
    exact ⟨⟨of Y, smul_mem_matrix_quadratic_forms (n := 16) (by decide) (e ▸ (α a - a).2)⟩,
      eq_add_of_sub_eq' (Subtype.ext e.symm)⟩

theorem main_result_matrix_quadratic_forms_3 (h : bounded_quadratic_form_existence) : bounded_integral_motive_existence := by
  obtain ⟨H, hH, h⟩ := h
  refine ⟨fun t => H (t + (16 ^ t) ^ t * 16), by fun_prop, fun κ G _ _ _ j ρ χ E t hκ dual map_aeval_2 ⟨conj, keep⟩ lin => ?_⟩
  obtain ⟨α, hα⟩ := exists_ring_aut_conjugation lin
  choose F alt pos conj using conj
  have hF s := equiv_iff_map_eq_action.1 (conj s)
  have trace (s a) : (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace := by
    refine sub_eq_zero.1 (zero_dvd_iff.1 (modular_ring_type.dvd_eventually (Dvd.intro 0 ?_)))
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : modular_ring_type) = (X.map (↑)).trace := by simp [Matrix.trace]
    rw [Int.cast_sub, t, t, hα, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul, sub_self, mul_zero]
  have adjoint (γ s u) (a b : integer_centralizer_subring j) (e : F u * b = (a : Matrix κ κ ℤ)ᵀ * F s) :
      F (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * F (γ * s) := modular_ring_type.phi_component_injective (by
    rw [int_matrix_map_mul_matrix_quadratic_forms_3, int_matrix_map_mul_matrix_quadratic_forms_3, transpose_map, hα, hα, hF, hF, group_action_mul_matrix_quadratic_forms, group_action_mul_matrix_quadratic_forms, ← hF, ← hF,
      ← group_action_matrix_product, ← group_action_transpose_product, ← transpose_map, ← int_matrix_map_mul_matrix_quadratic_forms_3, ← int_matrix_map_mul_matrix_quadratic_forms_3, e])
  let π : modular_ring_type →+* ZMod 16 := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  let φ := ((π.mapMatrix.toMonoidHom.comp ρ).prod (π.toMonoidHom.comp χ)).toHomUnits
  have ker {s} (hs : s ∈ φ.ker) : π.mapMatrix (ρ s) = 1 ∧ π (χ s) = 1 := Prod.ext_iff.1 (congrArg Units.val hs)
  have fix (s) {u} (hu : u ∈ φ.ker) : F (s * u) = F s := modular_ring_type.phi_component_injective (by
    rw [hF, hF, group_action_mul_matrix_quadratic_forms, ← equiv_iff_map_eq_action.1 (keep u (ker hu).1 (ker hu).2)])
  have one (u) (hu : u ∈ φ.ker) : α u = 1 :=
    (map_aeval_2.alt_preserves_relation (alt 1) (pos 1) (conj 1)).aut_trivial_under_conditions t.factorial_ne_zero (trace u)
      (fun a b e => by simpa only [mul_one, ← fix 1 hu, one_mul] using adjoint u 1 1 a b e) fun a => by
        have := congrArg π.mapMatrix (hα u a)
        rw [map_mul, map_mul, (ker hu).1, (ker (inv_mem hu)).1, one_mul, mul_one] at this
        exact this.symm
  have inj := Units.val_injective.comp (QuotientGroup.kerLift_injective φ)
  let _ := Fintype.ofInjective _ inj
  have d := Nat.factorial_dvd_factorial (le_self_add (a := t) (b := (16 ^ t) ^ t * 16))
  let D : G ⧸ φ.ker → Matrix κ κ ℤ := Quotient.lift F fun s u e => by
    rw [← fix s (QuotientGroup.leftRel_apply.1 e), mul_inv_cancel_left]
  obtain ⟨r, y, k⟩ := h κ (G ⧸ φ.ker) j (QuotientGroup.lift _ α one) D _ (hκ.trans le_self_add)
    ((Fintype.card_le_of_injective _ inj).trans (le_add_left (by
      rw [Fintype.card_prod, ← Fintype.card_congr of, Fintype.card_fun, Fintype.card_fun, ZMod.card]
      exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hκ) _).trans
        (Nat.pow_le_pow_right (by positivity) hκ))))) (dual.val_aeval_dvd d)
    (by rintro ⟨s⟩; exact (map_aeval_2.alt_preserves_relation (alt s) (pos s) (conj s)).val_aeval_dvd d) (by rintro ⟨s⟩; exact trace s)
    (by rintro ⟨γ⟩ ⟨s⟩ ⟨u⟩; exact adjoint γ s u)
  refine ⟨_, k, fun γ => equiv_iff_map_eq_action.2 ?_⟩
  change (Int.castRingHom modular_ring_type).mapMatrix _ = group_action_on_matrices ρ χ γ ((Int.castRingHom modular_ring_type).mapMatrix _)
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => (Fintype.sum_equiv (Equiv.mulLeft (γ : G ⧸ φ.ker)) _ _ ?_).symm
  have term (s) : ((α s (y i) : Matrix κ κ ℤ)ᵀ * F s * α s (y i)).map ((↑) : ℤ → modular_ring_type) =
      group_action_on_matrices ρ χ s (((y i : Matrix κ κ ℤ).map (↑))ᵀ * E.map (↑) * (y i : Matrix κ κ ℤ).map (↑)) := by
    rw [int_matrix_map_mul_matrix_quadratic_forms_3, int_matrix_map_mul_matrix_quadratic_forms_3, transpose_map, hα, hF, group_action_matrix_product, group_action_transpose_product]
  rintro ⟨s⟩
  exact ((congrArg _ (term s)).trans (group_action_mul_matrix_quadratic_forms ρ χ γ s _).symm).trans (term (γ * s)).symm

end matrix_quadratic_forms_2
