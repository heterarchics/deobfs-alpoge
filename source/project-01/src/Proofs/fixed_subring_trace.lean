import Proofs.twisted_conjugation_action
import Proofs.matrix_quadratic_forms_4

namespace matrix_quadratic_forms_2

open Matrix

section
variable {κ G : Type} [Fintype κ] [DecidableEq κ] [Group G] {j : Matrix κ κ ℝ}

private def fixed_subring_of_action (α : G →* RingAut (integer_centralizer_subring j)) : Subring (Matrix κ κ ℤ) :=
  (⨅ s, RingHom.eqLocus (α s).toRingHom (RingHom.id _)).map (integer_centralizer_subring j).subtype

private theorem mem_fixed_subring_iff_matrix_quadratic_forms {α : G →* RingAut (integer_centralizer_subring j)} {a : Matrix κ κ ℤ} :
    a ∈ fixed_subring_of_action α ↔ ∃ h : a ∈ integer_centralizer_subring j, ∀ s, α s ⟨a, h⟩ = ⟨a, h⟩ := by
  simp [fixed_subring_of_action, Subring.mem_iInf, RingHom.mem_eqLocus]

private theorem exists_map_global [Fintype G] (α : G →* RingAut (integer_centralizer_subring j)) {d : ℕ} (dual : trace_pairing_representative j d)
    (trace : ∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) (φ : fixed_subring_of_action α →+ ℤ) :
    ∃ b : fixed_subring_of_action α, ∀ a : fixed_subring_of_action α, (a * b : Matrix κ κ ℤ).trace = (Fintype.card G ^ 2 * d : ℕ) * φ a := by
  have mem (a : integer_centralizer_subring j) : ((∑ s, α s a : integer_centralizer_subring j) : Matrix κ κ ℤ) ∈ fixed_subring_of_action α :=
    mem_fixed_subring_iff_matrix_quadratic_forms.2 ⟨(∑ s, α s a).2, fun u => by
      change α u (∑ s, α s a) = ∑ s, α s a
      rw [map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun s => by simp⟩
  let T : integer_centralizer_subring j →+ fixed_subring_of_action α := .mk' (fun a => ⟨_, mem a⟩) fun a b => by
    ext1
    simp [Finset.sum_add_distrib]
  obtain ⟨b, hb⟩ := dual (φ.comp T)
  refine ⟨T b, fun a => ?_⟩
  obtain ⟨ha, fix⟩ := mem_fixed_subring_iff_matrix_quadratic_forms.1 a.2
  have one : T ⟨a, ha⟩ = Fintype.card G • a := by
    ext1
    simp [T, fix]
  have two (s : G) : ((a : Matrix κ κ ℤ) * (α s b : Matrix κ κ ℤ)).trace = d * (Fintype.card G * φ a) := by
    have := trace s (⟨a, ha⟩ * b)
    rw [map_mul, fix, Subring.coe_mul, Subring.coe_mul, hb, AddMonoidHom.comp_apply, one, map_nsmul] at this
    simpa using this
  change ((a : Matrix κ κ ℤ) * ((∑ s, α s b : integer_centralizer_subring j) : Matrix κ κ ℤ)).trace = _
  rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum, trace_sum]
  simp only [two]
  simp
  ring

end

def bounding_function_t_matrix_quadratic_forms_2 (t : ℕ) : ℕ := scaled_bound_function_definition (t + ((16 ^ t) ^ t) ^ 2 * t.factorial)

theorem bounding_function_computable_matrix_quadratic_forms_2 : Computable bounding_function_t_matrix_quadratic_forms_2 :=
  scaled_bound_function_computability.comp (g := fun t : ℕ => t + ((16 ^ t) ^ t) ^ 2 * t.factorial) (by fun_prop)

theorem main_pos_semidef_result : ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
    (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ modular_ring_type) (χ : G →* modular_ring_type) (E E' : Matrix κ κ ℤ) (t : ℕ),
    Fintype.card κ ≤ t → trace_pairing_representative j t.factorial → polarization_condition_matrix_quadratic_forms_2 j E t.factorial → polarization_condition_matrix_quadratic_forms_2 j E' t.factorial →
    (∀ s, modular_polarization_relation (ρ s) (χ s) E E) → (∀ s, modular_polarization_relation (ρ s) (χ s) E' E') →
    (∀ s a, intertwining_matrix j j a → ∃ a', intertwining_matrix j j a' ∧ galois_theta_compatibility (ρ s) (ρ s) a a') →
    ∃ u, IsUnit u ∧ intertwining_matrix j j u ∧ (∀ s, galois_theta_compatibility (ρ s) (ρ s) u u) ∧
      (jᵀ * (bounding_function_t_matrix_quadratic_forms_2 t • E - uᵀ * E' * u).map ((↑) : ℤ → ℝ)).PosSemidef := by
  intro κ G _ _ _ j ρ χ E E' t hκ dual map_aeval_2 computable_composed_eval_of_encoded_polynomial conj conj' lin
  obtain ⟨α, hα⟩ := exists_ring_aut_conjugation lin
  have trace (s a) : (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace := by
    refine sub_eq_zero.1 (zero_dvd_iff.1 (modular_ring_type.dvd_eventually (Dvd.intro 0 ?_)))
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : modular_ring_type) = (X.map (↑)).trace := by simp [Matrix.trace]
    rw [Int.cast_sub, t, t, hα, trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul, sub_self, mul_zero]
  have adjoint {F} (hF : ∀ s, modular_polarization_relation (ρ s) (χ s) F F) (s) (a b : integer_centralizer_subring j)
      (e : F * b = (a : Matrix κ κ ℤ)ᵀ * E) : F * α s b = (α s a : Matrix κ κ ℤ)ᵀ * E := modular_ring_type.phi_component_injective (by
    rw [int_matrix_map_mul_matrix_quadratic_forms_3, int_matrix_map_mul_matrix_quadratic_forms_3, transpose_map, hα, hα, equiv_iff_map_eq_action.1 (hF s),
      equiv_iff_map_eq_action.1 (conj s), ← group_action_matrix_product, ← group_action_transpose_product, ← transpose_map,
      ← int_matrix_map_mul_matrix_quadratic_forms_3, ← int_matrix_map_mul_matrix_quadratic_forms_3, e])
  let π : modular_ring_type →+* ZMod 16 := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  let φ := (π.mapMatrix.toMonoidHom.comp ρ).toHomUnits
  have ker {s} (hs : s ∈ φ.ker) : π.mapMatrix (ρ s) = 1 := congrArg Units.val hs
  have one (u) (hu : u ∈ φ.ker) : α u = 1 :=
    map_aeval_2.aut_trivial_under_conditions t.factorial_ne_zero (trace u) (adjoint conj u) fun a => by
      have := congrArg π.mapMatrix (hα u a)
      rw [map_mul, map_mul, ker hu, ker (inv_mem hu), one_mul, mul_one] at this
      exact this.symm
  have inj := Units.val_injective.comp (QuotientGroup.kerLift_injective φ)
  let _ := Fintype.ofInjective _ inj
  have card : Fintype.card (G ⧸ φ.ker) ≤ (16 ^ t) ^ t := (Fintype.card_le_of_injective _ inj).trans (by
    rw [← Fintype.card_congr of, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hκ) _).trans
      (Nat.pow_le_pow_right (by positivity) hκ))
  have d := Nat.factorial_dvd_factorial (le_self_add (a := t) (b := ((16 ^ t) ^ t) ^ 2 * t.factorial))
  let β := QuotientGroup.lift _ α one
  have closed {F} (predicate_pullback_along_sigma : polarization_condition_matrix_quadratic_forms_2 j F t.factorial) (hF : ∀ s, modular_polarization_relation (ρ s) (χ s) F F) :
      ∀ a ∈ fixed_subring_of_action β, ∀ b, F * b = aᵀ * E → b ∈ fixed_subring_of_action β := fun a ha b e => by
    obtain ⟨ha, fix⟩ := mem_fixed_subring_iff_matrix_quadratic_forms.1 ha
    refine mem_fixed_subring_iff_matrix_quadratic_forms.2 ⟨predicate_pullback_along_sigma.mem_under_E map_aeval_2 ha e, ?_⟩
    rintro ⟨s⟩
    have := adjoint hF s ⟨a, ha⟩ ⟨b, predicate_pullback_along_sigma.mem_under_E map_aeval_2 ha e⟩ e
    rw [show α s ⟨a, ha⟩ = ⟨a, ha⟩ from fix s, ← e] at this
    obtain ⟨D, hD⟩ := predicate_pullback_along_sigma.exponent
    have q := congrArg (D * ·) this
    simp only [← mul_assoc, hD, smul_mul_assoc, one_mul] at q
    exact Subtype.ext (Matrix.ext fun x y => nsmul_right_injective t.factorial_ne_zero (congrFun₂ q x y))
  obtain ⟨u, hu, unit, pos⟩ := main_existence_pos_semidef κ j (fixed_subring_of_action β) E E' _ (hκ.trans le_self_add)
    (fun a ha => (mem_fixed_subring_iff_matrix_quadratic_forms.1 ha).1)
    (map_aeval_2.val_aeval_dvd d) (computable_composed_eval_of_encoded_polynomial.val_aeval_dvd d) (closed map_aeval_2 conj) (closed computable_composed_eval_of_encoded_polynomial conj') fun ψ => by
      obtain ⟨m, hm⟩ : Fintype.card (G ⧸ φ.ker) ^ 2 * t.factorial ∣
          (t + ((16 ^ t) ^ t) ^ 2 * t.factorial).factorial :=
        Nat.dvd_factorial (Nat.mul_pos (pow_pos Fintype.card_pos _) t.factorial_pos)
          (le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left card _)))
      refine (exists_map_global β dual (by rintro ⟨s⟩; exact trace s) (m • ψ)).imp fun b e a => (e a).trans ?_
      simp [hm, mul_assoc]
  obtain ⟨hu, fix⟩ := mem_fixed_subring_iff_matrix_quadratic_forms.1 hu
  refine ⟨u, unit, diag_iff_mem.2 hu, fun s => ?_, pos⟩
  have := hα s ⟨u, hu⟩
  rw [show α s ⟨u, hu⟩ = ⟨u, hu⟩ from fix s] at this
  rw [galois_theta_compatibility]
  conv_rhs => rw [show u.map ((↑) : ℤ → modular_ring_type) = _ from this, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

end matrix_quadratic_forms_2
