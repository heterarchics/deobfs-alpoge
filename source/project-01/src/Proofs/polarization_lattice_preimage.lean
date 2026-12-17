import Proofs.transcendence_witness
import Proofs.small_height_polynomial

set_option autoImplicit false
namespace transcendence_main_conjectures.height_polynomial_embedding
open MvPolynomial derivation_frame_existence.primcodable_structure

theorem exists_preimage_in_lattice (pair_eliminate : derivation_frame_existence.primcodable_structure.closure_under_arithmetic) (wd : derivation_frame_existence.primcodable_structure.bounded_coefficient_characterization) (ch : derivation_frame_existence.primcodable_structure.primitive_recursive_height_discriminant) (grw : transcendence_main_conjectures.valuation_extension_and_approximation) : transcendence_main_conjectures.exists_computable_resolution_of_rationals_transcendence_main_conjectures := by
  obtain ⟨E₀, p0, k, conditional_select, H⟩ := ch
  refine ⟨fun b => E₀ b + 3 ^ 2 ^ k b, ((pair_eliminate _ _).2 p0.to_comp ((pair_eliminate _ _).2 (Computable.const 3) ((pair_eliminate _ _).2 (Computable.const 2) conditional_select).2.2.1).2.2.1).1, ?_⟩
  rintro b m p c τ u f ⟨p1, pb, tuple_x, lower_half_digit, fr, pair_zero_eq_eq, t0, v, ratio_le_sum_cross, embed_real_vector⟩
  have box_power : 1 ≤ b := le_trans p1 pb
  obtain ⟨q, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, existence_of_z_v_t_pi⟩ : ∃ q : Bool ⊕ Fin p ⊕ Fin c × Fin p → ℚ, q (.inl true) = f ∧ q (.inl false) = 1 ∧ (∀ a, q (.inr (.inl a)) = τ a) ∧
      ∀ j i, q (.inr (.inr (j, i))) = u j i := ⟨Sum.elim (cond · f 1) (Sum.elim τ fun x => u x.1 x.2), rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨y, parameter_y_at_least_one, y2⟩ : ∃ y : (Bool ⊕ Fin p ⊕ Fin c × Fin p) × Bool → ℤ, (∀ t, y (t, true) = (q t).num) ∧ ∀ t, y (t, false) = (q t).den :=
    ⟨fun x => cond x.2 (q x.1).num (q x.1).den, fun _ => rfl, fun _ => rfl⟩
  have sup_valuation_of_finite_family : ∀ x, Val b (fun x => (y x : ℚ)) (y x) := fun x => ⟨X x, (wd _ _ b).1 (sum_x_coords x box_power).1 (sum_x_coords x box_power).2, aeval_X _ x⟩
  have rational_units_to_U_map : ∀ t, scaled_val_at_bound b (fun x => (y x : ℚ)) (q t) := fun t => by
    refine ⟨_, ?_, sup_valuation_of_finite_family (t, false), ?_⟩
    · rw [y2]
      exact Int.cast_ne_zero.2 (Int.natCast_ne_zero.2 (q t).den_nz)
    · rw [y2, Int.cast_natCast, Rat.den_mul_eq_num, ← parameter_y_at_least_one]
      exact sup_valuation_of_finite_family _
  have fourier_coefficient : herbrand_method_condition (E₀ b) b (fun x => (y x : ℚ)) τ := by
    refine ⟨c, tuple_x, m, lower_half_digit, u, v, fun _ => 1, f, fun P w => fr P (((wd _ P _).2.2 w).1 _ (Nat.le_add_right _ _)), pair_zero_eq_eq, field_extension_valuation_closure ▸ rational_units_to_U_map _,
      fun a => ⟨t0 a, ev_negation_identity a ▸ rational_units_to_U_map _⟩, fun j => ⟨one_ne_zero, (ratio_le_sum_cross j).1, existence_of_t_and_pi ▸ rational_units_to_U_map _, fun i => ⟨existence_of_z_v_t_pi j i ▸ rational_units_to_U_map _, (ratio_le_sum_cross j).2 i⟩⟩,
      fun k => embed_real_vector fun j => .inl (k j), fun k => ?_⟩
    obtain ⟨N, n1, real_combined_power_bound, Q, h1, h2⟩ := embed_real_vector k
    simp only [mul_one]
    refine ⟨N, n1, real_combined_power_bound, Q, fun j => ?_, h2⟩
    obtain ⟨_, ⟨a, a1, rfl⟩, e⟩ := h1 j
    refine ((grw ℚ (Fin c) (fun j => sigma_tendsto_at_top (to_matrix (u j) (v j) ^ m / f) τ (u j) 1 (k j)) (Q j)).1 _ _
      (Function.Embedding.inl.trans Function.Embedding.inr) b b le_rfl rfl).1 ⟨_, ⟨fun w => a (Option.map
        (Function.Embedding.inl.trans Function.Embedding.inr : Fin c ↪ Unit ⊕ Fin c ⊕ Fin c) ∘ w), fun _ => a1 _, rfl⟩, Eq.trans ?_ e⟩
    refine power_product_in (Function.Embedding.inl.trans Function.Embedding.inr : Fin c ↪ Unit ⊕ Fin c ⊕ Fin c)
      (Sum.elim (fun _ => 0) (Sum.elim (fun j => sigma_tendsto_at_top (to_matrix (u j) (v j) ^ m / f) τ (u j) 1 (k j)) fun _ => 0)) ?_ a
    rintro (_ | i | _) n
    exacts [rfl, absurd ⟨i, rfl⟩ n, rfl]
  obtain ⟨P, d1, d2, z, n⟩ := rel τ ⟨0, p1⟩ (H b b p 1 _ ℚ _ τ le_rfl pb one_pos fourier_coefficient (fun O _ i => intCast_mem O _) ⟨0, p1⟩)
    (Nat.le_add_left _ (E₀ b))
  exact n (fr P ((wd _ P _).1 d1 d2) z)

end transcendence_main_conjectures.height_polynomial_embedding
