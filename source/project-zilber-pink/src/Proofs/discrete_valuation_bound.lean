import Proofs.bounded_complex_properties
import Proofs.valuation_dominance_approximation

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.matrix_group_action_vanishing
open Polynomial fast_growing_bounds_algebraic.K
variable {V : ValuationSubring ℂ} {R p : ℕ} {z : ℂ}

theorem comap_neBot_2 (hp : p.Prime) (l : V.valuation p < 1) : V ≠ ⊤ := by
  rintro rfl
  have := (ValuationSubring.valuation_le_one_iff ⊤ (p : ℂ)⁻¹).2 trivial
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hp.ne_zero)))] at this
  exact l.not_ge this
open Classical in
theorem valuation_of_integers_is_discrete (bounded_complex_number_property_holds_root_norm_and_integrality : bounded_complex_number) (hp : p.Prime) (b : R < p) (l : V.valuation p < 1) (h : vanishing_ideal_cone_geometry R z) : V.valuation z = if z = 0 then 0 else 1 := by
  split_ifs with e
  · simp [e]
  have := (V.valuation_le_one_iff _).2 ((bounded_complex_number_property_holds_root_norm_and_integrality R _ (bounded_complex_number_property_holds_root_norm_and_integrality R z h).2.2.1).2.2.2.2.2.1 p hp b V l)
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 e))] at this
  exact le_antisymm ((V.valuation_le_one_iff _).2 ((bounded_complex_number_property_holds_root_norm_and_integrality R z h).2.2.2.2.2.1 p hp b V l)) this
theorem v_invariant_under_proj (bounded_complex_number_property_holds_root_norm_and_integrality : bounded_complex_number) : eval_subst_valuation := by
  intro R S _ d h p hp b V l
  obtain ⟨q, hq, c, W, m, s⟩ := h R
  have k : ∀ P : MvPolynomial (derivation_basis_structure.ι ℂ Unit) ℂ, analytic_path_structure R P → vanishing_ideal_cone_geometry R (ev () P) := fun P h => by
    have : IsEmpty (derivation_basis_structure.ι ℂ Unit) := inferInstanceAs (IsEmpty Empty)
    rw [ev, MvPolynomial.eq_C_of_isEmpty P, MvPolynomial.eval_C]; exact h.2 0
  refine d ⟨W, comap_neBot_2 hq m⟩ () ⟨V, comap_neBot_2 hp l⟩ () (fun P Q u v => ?_) s
  show W.valuation _ ≤ W.valuation _ ↔ V.valuation _ ≤ V.valuation _
  rw [valuation_of_integers_is_discrete bounded_complex_number_property_holds_root_norm_and_integrality hq c m (k P u), valuation_of_integers_is_discrete bounded_complex_number_property_holds_root_norm_and_integrality hq c m (k Q v), valuation_of_integers_is_discrete bounded_complex_number_property_holds_root_norm_and_integrality hp b l (k P u), valuation_of_integers_is_discrete bounded_complex_number_property_holds_root_norm_and_integrality hp b l (k Q v)]
  split_ifs <;> simp
theorem root_set_finite_in_char_zero (R : ℕ) : {z : ℂ | vanishing_ideal_cone_geometry R z}.Finite := by
  classical
  refine (bUnion_roots_finite (Int.castRingHom ℂ) R (Set.finite_Icc (-R : ℤ) R)).subset fun z ⟨P, a, b, c, d⟩ =>
    Set.mem_iUnion₂.2 ⟨P, ⟨b, fun i => abs_le.1 (c i)⟩, Multiset.mem_toFinset.2 ((mem_roots
      ((Polynomial.map_ne_zero_iff Int.cast_injective).2 a)).2 ((eval_map _ _).trans d))⟩
theorem bounded_complex_number_implies_polynomial_evasion_bounds (bounded_complex_number_property_holds_root_norm_and_integrality : bounded_complex_number) : gl_lift_valuation_cover := by
  intro R S V c r d un h x xV y s
  by_contra n
  obtain ⟨x0, y2, one_le_y_x⟩ := tower_one_lower_bound (R := R) xV (le_trans (by norm_num) (show 65536 ≤ R from r)) (show R ≤ A 1 R from (lt_ack_right 6 R).le) n
  obtain ⟨u, u1, k⟩ := index_type_constructor (root_set_finite_in_char_zero R) (fun z t => ⟨integral_implies_mem_R (bounded_complex_number_property_holds_root_norm_and_integrality R z t).2.2.2.2.1, integral_implies_mem_R (bounded_complex_number_property_holds_root_norm_and_integrality R _ (bounded_complex_number_property_holds_root_norm_and_integrality R z t).2.2.1).2.2.2.2.1⟩) xV x0 y2.le one_le_y_x
  have h_scaled_construction : u * x ∈ V := mul_mem ((V.valuation_le_one_iff u).1 u1.le) xV
  have t0 : ((c.factorial : ℂ) * (u * x)) ^ c ≠ 0 := pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 c.factorial_ne_zero)
    (mul_ne_zero (by rintro rfl; simp at u1) x0))
  have kernel_vanishes_on_range_complement : V ≠ ⊤ := by rintro rfl; exact n trivial
  have s' : S V (u * x, y) := by simpa using un x y u 1 u1 (map_one _) s
  have := h _ h_scaled_construction _ (d ⟨V, kernel_vanishes_on_range_complement⟩ (u * x, y) ⟨V, kernel_vanishes_on_range_complement⟩ (u * x, ((c.factorial * (u * x)) ^ c)⁻¹ * y)
    (k _ (tail_span (pow_mem (mul_mem (natCast_mem V _) h_scaled_construction) c) t0)) s')
  rw [mul_inv_cancel_left₀ t0] at this
  exact y2.not_ge ((V.valuation_le_one_iff y).2 this)

end fast_growing_bounds_algebraic.matrix_group_action_vanishing
