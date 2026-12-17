import Proofs.lattice_matrix_transfer

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.bounded_lift_condition
open Matrix
open Fintype (card)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

section form
variable {R : Type} [CommRing R]
def monomial_power_basis (E a b : Matrix ι ι R) : R := E.det * (a * E.adjugate * bᵀ * E).trace
theorem det_adjugate_form_linear_first_arg (E x y z : Matrix ι ι R) (n : ℕ) : monomial_power_basis E (x + n • y) z = monomial_power_basis E x z + n * monomial_power_basis E y z := by
  simp only [monomial_power_basis, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul]
  rw [nsmul_eq_mul]; ring
theorem det_adjugate_form_linear_second_arg (E x y z : Matrix ι ι R) (n : ℕ) : monomial_power_basis E z (x + n • y) = monomial_power_basis E z x + n * monomial_power_basis E z y := by
  simp only [monomial_power_basis, transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul]
  rw [nsmul_eq_mul]; ring
theorem integer_trace_cast_commutes (a : Matrix ι ι ℤ) : ((a.trace : ℤ) : R) = (integer_matrix_cocycle R a).trace := AddMonoidHom.map_trace (Int.castRingHom R) a
theorem bilinear_form_int_to_ring_cast (E a b : Matrix ι ι ℤ) : ((monomial_power_basis E a b : ℤ) : R) = monomial_power_basis (integer_matrix_cocycle R E) (integer_matrix_cocycle R a) (integer_matrix_cocycle R b) := by
  have e : integer_matrix_cocycle R E.adjugate = (integer_matrix_cocycle R E).adjugate := (Int.castRingHom R).map_adjugate E
  have d : ((E.det : ℤ) : R) = (integer_matrix_cocycle R E).det := (Int.castRingHom R).map_det E
  rw [monomial_power_basis, Int.cast_mul, d, integer_trace_cast_commutes, int_matrix_cast_mul, int_matrix_cast_mul, int_matrix_cast_mul, e]
  rfl
theorem bilinear_form_conjugation_invariant {E ρ ρ' : Matrix ι ι R} {χ : R} (h1 : ρ' * ρ = 1) (h2 : ρ * ρ' = 1) (hE : ρᵀ * E * ρ = χ • E) (a b : Matrix ι ι R) :
    monomial_power_basis E (ρ * a * ρ') (ρ * b * ρ') = monomial_power_basis E a b := by
  have t : ρ'ᵀ * ρᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
  have nat_index_eq : χ • (ρ' * E.adjugate * ρ'ᵀ) * E = E.det • 1 := by
    rw [Matrix.smul_mul, ← Matrix.mul_smul, ← hE]
    calc _ = ρ' * (E.adjugate * (ρ'ᵀ * ρᵀ) * E) * ρ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [t, Matrix.mul_one, adjugate_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]
  have pair_two_eq_add : E.det • χ • (ρ' * E.adjugate * ρ'ᵀ) = E.det • E.adjugate := by
    have := congrArg (· * E.adjugate) nat_index_eq
    simp only [Matrix.mul_assoc _ E, mul_adjugate] at this
    rwa [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at this
  have pair_three_eq_mul : (ρ * a * ρ' * E.adjugate * (ρ * b * ρ')ᵀ * E).trace = (a * (χ • (ρ' * E.adjugate * ρ'ᵀ)) * bᵀ * E).trace := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_smul, ← hE]
    simp only [transpose_mul, ← Matrix.mul_assoc]
    rw [trace_mul_comm _ ρ]
    simp only [← Matrix.mul_assoc]
  have pair_four_eq_neg : ∀ X, E.det * (a * X * bᵀ * E).trace = (a * (E.det • X) * bᵀ * E).trace := fun X => by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [monomial_power_basis, monomial_power_basis, pair_three_eq_mul, pair_four_eq_neg, pair_two_eq_add, pair_four_eq_neg]
end form

open scoped MatrixOrder in
theorem bilinear_form_positive_definite {E j a : Matrix ι ι ℝ} (hQ : (jᵀ * E).PosDef) (c : a * j = j * a) (a0 : a ≠ 0) : 0 < monomial_power_basis E a a := by
  obtain ⟨_, ⟨C, rfl⟩, e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hQ.isStrictlyPositive
  obtain ⟨C, C', h2, h1⟩ := C
  replace e : jᵀ * E = Cᵀ * C := by simpa [star_eq_conjTranspose] using e
  have t : C'ᵀ * Cᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
  have i : C' * C'ᵀ * jᵀ * E = 1 := by
    rw [Matrix.mul_assoc, e, Matrix.mul_assoc, ← Matrix.mul_assoc C'ᵀ, t, Matrix.one_mul, h1]
  have d : E.det ≠ 0 := (isUnit_det_of_left_inverse i).ne_zero
  have ad : E.adjugate = E.det • (C' * C'ᵀ * jᵀ) := by
    rw [← Matrix.one_mul E.adjugate, ← i, Matrix.mul_assoc _ E, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have c' : jᵀ * aᵀ = aᵀ * jᵀ := by rw [← transpose_mul, c, transpose_mul]
  have k : (a * (C' * C'ᵀ * jᵀ) * aᵀ * E).trace = (C * a * C' * (C * a * C')ᴴ).trace := by
    calc _ = (a * C' * C'ᵀ * (jᵀ * aᵀ) * E).trace := by simp only [Matrix.mul_assoc]
      _ = (a * C' * C'ᵀ * aᵀ * Cᵀ * C).trace := by rw [c']; simp only [Matrix.mul_assoc, e]
      _ = _ := by rw [trace_mul_comm, conjTranspose_eq_transpose_of_trivial]; simp only [transpose_mul, Matrix.mul_assoc]
  have p : 0 < (C * a * C' * (C * a * C')ᴴ).trace := (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun z => a0 (by
    have := congrArg (C' * · * C) (trace_mul_conjTranspose_self_eq_zero_iff.1 z)
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul] at this
    rwa [Matrix.mul_assoc, h1, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] at this)
  rw [monomial_power_basis, ad, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, k, smul_eq_mul, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 d) p

theorem holds_operator_norm_indicator_properties {E : Matrix ι ι ℤ} {S : AddSubgroup (Matrix ι ι ℤ)} {clifford_algebra_relations : Matrix ι ι ℤ → Matrix ι ι ℤ → Prop} (pos : ∀ a ∈ S, a ≠ 0 → 0 < monomial_power_basis E a a)
    (ex : ∀ a ∈ S, ∃ b ∈ S, clifford_algebra_relations a (a + 4 • b)) (inv : ∀ a a' b b', clifford_algebra_relations a a' → clifford_algebra_relations b b' → monomial_power_basis E a' b' = monomial_power_basis E a b) : ∀ a ∈ S, clifford_algebra_relations a a := by
  have nn : ∀ a ∈ S, 0 ≤ monomial_power_basis E a a := fun a m => by
    by_cases z : a = 0
    · simp [z, monomial_power_basis]
    · exact (pos a m z).le
  suffices h : ∀ n : ℕ, ∀ a ∈ S, monomial_power_basis E a a < n → clifford_algebra_relations a a from fun a m => h ((monomial_power_basis E a a).toNat + 1) a m (by omega)
  intro n
  induction n with
  | zero => exact fun a m h => (h.not_ge (nn a m)).elim
  | succ n ih =>
    intro a m h
    obtain ⟨b, lower_half_digit, r⟩ := ex a m
    by_cases z : b = 0
    · simpa [z] using r
    have p := pos b lower_half_digit z
    have field_extension_valuation_closure := inv _ _ _ _ r r
    have existence_of_t_and_pi := nn _ (S.add_mem m (S.nsmul_mem lower_half_digit 2))
    rw [det_adjugate_form_linear_first_arg, det_adjugate_form_linear_second_arg, det_adjugate_form_linear_second_arg] at field_extension_valuation_closure existence_of_t_and_pi
    have ev_negation_identity := inv _ _ _ _ r (ih b lower_half_digit (by push_cast at *; omega))
    rw [det_adjugate_form_linear_first_arg] at ev_negation_identity
    push_cast at ev_negation_identity
    omega

def zmod4_eval_ring_hom : modular_family_torsion →+* ZMod 4 := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) 4).comp modular_family_torsion.subtype
theorem zmod4_map_matrix_compat (a : Matrix ι ι ℤ) : zmod4_eval_ring_hom.mapMatrix (integer_matrix_cocycle modular_family_torsion a) = integer_matrix_cocycle (ZMod 4) a := by ext; simp
theorem inj (restricted_product_properties_main : restricted_product_properties) : Function.Injective (Int.cast : ℤ → modular_family_torsion) :=
  (injective_iff_map_eq_zero (Int.castRingHom modular_family_torsion)).2 fun b h => zero_dvd_iff.1 (restricted_product_properties_main.2.2.2.1 0 b 0 ((smul_zero _).trans h.symm))

variable {Γ : Type} [Group Γ] {L : graded_system Γ ι}
theorem rho_mul_inv_eq_one (s : Γ) : L.ρ s * L.ρ s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem rho_inv_mul_eq_one (s : Γ) : L.ρ s⁻¹ * L.ρ s = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem mul_cancel_right_of_inv (nilpotent_ideal_membership : compatible_tau_lie L L) (s : Γ) (a : Matrix ι ι ℤ) (m : a ∈ Hom L L ⊥) : ∃ a' ∈ Hom L L ⊥, integer_matrix_cocycle modular_family_torsion a' = L.ρ s * integer_matrix_cocycle modular_family_torsion a * L.ρ s⁻¹ :=
  let ⟨a', m', e⟩ := nilpotent_ideal_membership s a m
  ⟨a', m', by rw [e, Matrix.mul_assoc, rho_mul_inv_eq_one, Matrix.mul_one]⟩

theorem triv (restricted_product_properties_main : restricted_product_properties) (main_result_block_matrix_equivalence : elliptic_torsion_conjecture) {χ : Γ → modular_family_torsion} (map_aeval_2 : hermitian_complex_structure χ L) (nilpotent_ideal_membership : compatible_tau_lie L L) {s : Γ} (hs : zmod4_eval_ring_hom.mapMatrix (L.ρ s) = 1) :
    ∀ a ∈ Hom L L ⊥, integer_matrix_cocycle modular_family_torsion a = L.ρ s * integer_matrix_cocycle modular_family_torsion a * L.ρ s⁻¹ := by
  obtain ⟨E, -, ⟨-, pd⟩, hE⟩ := map_aeval_2
  have hs' : zmod4_eval_ring_hom.mapMatrix (L.ρ s⁻¹) = 1 := by rw [← one_mul (zmod4_eval_ring_hom.mapMatrix _), ← hs, ← map_mul, rho_mul_inv_eq_one, map_one, hs]
  refine holds_operator_norm_indicator_properties (E := E) (clifford_algebra_relations := fun a a' => integer_matrix_cocycle modular_family_torsion a' = L.ρ s * integer_matrix_cocycle modular_family_torsion a * L.ρ s⁻¹) (fun a m z => ?_) (fun a m => ?_) fun a a' b b' p q => inj restricted_product_properties_main ?_
  · have := bilinear_form_positive_definite pd m.1 fun e => z (by ext i k; simpa using congrFun (congrFun e i) k)
    rw [← bilinear_form_int_to_ring_cast] at this
    exact_mod_cast this
  · obtain ⟨a', m', e⟩ := mul_cancel_right_of_inv nilpotent_ideal_membership s a m
    have f := congrArg zmod4_eval_ring_hom.mapMatrix e
    rw [map_mul, map_mul, hs, hs', one_mul, mul_one, zmod4_map_matrix_compat, zmod4_map_matrix_compat] at f
    choose b hb using fun i k => (ZMod.intCast_eq_intCast_iff_dvd_sub (a i k) (a' i k) 4).1 (congrFun (congrFun f i) k).symm
    have g : 4 • Matrix.of b = a' - a := by ext i k; rw [Matrix.sub_apply, hb, Matrix.smul_apply, nsmul_eq_mul]; rfl
    exact ⟨.of b, (main_result_block_matrix_equivalence Γ ι ι L L).1 ⊥ 4 _ four_pos (g ▸ sub_mem m' m), by rw [g, add_sub_cancel, e]⟩
  · rw [bilinear_form_int_to_ring_cast, bilinear_form_int_to_ring_cast, p, q, bilinear_form_conjugation_invariant (rho_inv_mul_eq_one s) (rho_mul_inv_eq_one s) (hE s)]
end complex_torus_lattice.P.bounded_lift_condition

open Matrix complex_torus_lattice.P.bounded_lift_condition in
theorem complex_torus_lattice.P.sum_adjugate_product_bound (restricted_product_properties_main : complex_torus_lattice.restricted_product_properties) (main_result_block_matrix_equivalence : complex_torus_lattice.elliptic_torsion_conjecture) (h_degree_bound_9 : complex_torus_lattice.list_extension_degree_bound) : complex_torus_lattice.projection_scalar_bound := by
  intro Γ ι _ _ _ L χ N Δ map_aeval_2 nilpotent_ideal_membership ⟨theta_nonvanishing_bound, pr⟩
  classical
  let π : Δ →* (Matrix ι ι (ZMod 4))ˣ := (((zmod4_eval_ring_hom.mapMatrix : Matrix ι ι modular_family_torsion →+* _) : Matrix ι ι modular_family_torsion →* _).comp (L.ρ.comp Δ.subtype)).toHomUnits
  have eq : ∀ s t : Δ, π s = π t → ∀ a ∈ Hom L L ⊥, L.ρ s * integer_matrix_cocycle modular_family_torsion a * L.ρ (s : Γ)⁻¹ = L.ρ t * integer_matrix_cocycle modular_family_torsion a * L.ρ (t : Γ)⁻¹ := fun s t h a m => by
    have k : π (t⁻¹ * s) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
    have e := triv restricted_product_properties_main main_result_block_matrix_equivalence map_aeval_2 nilpotent_ideal_membership (s := (t : Γ)⁻¹ * s) (congrArg Units.val k) a m
    conv_rhs => rw [e]
    simp only [← Matrix.mul_assoc, ← map_mul]
    rw [Matrix.mul_assoc _ _ (L.ρ (t : Γ)⁻¹), ← map_mul]
    congr 3 <;> group
  choose rep hr using fun g : π.range => g.2
  let _ := Fintype.ofFinite π.range
  refine ⟨Fintype.card π.range, ?_, mul_pos Fintype.card_pos theta_nonvanishing_bound, fun x => ?_⟩
  · have := Nat.card_le_card_of_injective (fun g : π.range => g.1.1) fun g g' h => Subtype.ext (Units.ext h)
    rwa [card_matrix, Nat.card_zmod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  obtain ⟨y, my, hy⟩ := pr x
  choose c relation_compose hc using fun g => mul_cancel_right_of_inv nilpotent_ideal_membership (rep g) y my
  have root_in_subfield : integer_matrix_cocycle modular_family_torsion (∑ g, c g) = ∑ g, L.ρ (rep g) * integer_matrix_cocycle modular_family_torsion y * L.ρ (rep g : Γ)⁻¹ := by
    rw [show integer_matrix_cocycle modular_family_torsion (∑ g, c g) = ∑ g, integer_matrix_cocycle modular_family_torsion (c g) from map_sum (Int.castRingHom modular_family_torsion).mapMatrix c _]
    simp only [hc]
  refine ⟨∑ g, c g, ⟨(sum_mem fun g _ => relation_compose g).1, fun t mt => ?_⟩, fun z substitution_preserves_property => ?_⟩
  · rw [root_in_subfield, Matrix.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft (π.rangeRestrict ⟨t, mt⟩)), Matrix.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [eq _ (⟨t, mt⟩ * rep g) (by rw [hr, map_mul, hr]; rfl) y my]
    simp only [Subgroup.coe_mul, _root_.mul_inv_rev, map_mul, Matrix.mul_assoc, rho_inv_mul_eq_one, Matrix.mul_one]
  have tr : ∀ g, (c g * z).trace = (y * z).trace := fun g => inj restricted_product_properties_main (by
    rw [integer_trace_cast_commutes, integer_trace_cast_commutes, int_matrix_cast_mul, int_matrix_cast_mul, hc, Matrix.mul_assoc, ← substitution_preserves_property.2 _ (inv_mem (rep g).2), ← Matrix.mul_assoc, trace_mul_comm]
    simp only [← Matrix.mul_assoc, rho_inv_mul_eq_one, Matrix.one_mul])
  have h := hy z ⟨substitution_preserves_property.1, fun s m => substitution_preserves_property.2 s (bot_le (a := Δ) m)⟩
  rw [Matrix.sub_mul, trace_sub, sub_eq_zero] at h ⊢
  rw [Matrix.sum_mul, trace_sum, mul_smul, Matrix.smul_mul, trace_smul, h]
  simp only [tr, Finset.sum_const, Finset.card_univ]
