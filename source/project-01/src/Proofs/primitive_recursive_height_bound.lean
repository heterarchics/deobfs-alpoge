import Proofs.height_bound_statement
import Proofs.tower_bound_height
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module
namespace derivation_frame_existence.primcodable_structure
open height_and_tower_bounds

theorem hypothesis_chain_implies_primitive_recursive_height : closure_under_arithmetic → bounded_coefficient_characterization → log_height_bounds_2 → main_height_bound_statement_computable_height_bounds_4 → bounded_height_framework_2.additive_point_functor.height_bound_conjunction_for_g → primitive_recursive_height_discriminant := by
  intro cp wd residue_ring_hom_residue_ring_homomorphism fl amf_construction
  have ad : ∀ f g : ℕ → ℕ, Primrec f → Primrec g → Primrec fun σ => f σ ^ g σ := fun f g a b => ((cp f g).1 a b).2.2.1
  have iterated_power_tower_bounded_height_finiteness : ∀ k : ℕ, (Primrec fun g : ℕ => diophantine_approximation_height_bounds.is_scalar_tower_map 3 (k * (g + 1) ^ 5)) ∧ Monotone fun g : ℕ => diophantine_approximation_height_bounds.is_scalar_tower_map 3 (k * (g + 1) ^ 5) := tower_primrec_monotone ad
  obtain ⟨T, ⟨prime_ideal, image_in_domain⟩, mono_product_construction⟩ : ∃ T, (Primrec T ∧ Monotone T) ∧ bounded_height_framework_2.additive_point_functor.auxiliary_height_bound_multivariable T := ⟨_, iterated_power_tower_bounded_height_finiteness _, amf_construction⟩
  obtain ⟨pE, C, constant_map_preserves_degree_bound, hC⟩ := const_nat_is_pred ad prime_ideal image_in_domain
  refine ⟨_, pE, C, constant_map_preserves_degree_bound, fun σ b p N ι K _ _ _ y τ tower_height_bound pb theta_nonvanishing_bound ⟨c, tuple_x, m, lower_half_digit, u, v, ξ, f, fr, pair_zero_eq_eq, _, h_intro_68, hj, c1, c2⟩ int i => (height_and_tower_bounds.one_2 τ i).trans ?_⟩
  choose R hR using fun k : Fin c × Fin p => ((hj k.1).2.2.2 k.2).2
  obtain ⟨t1, t2, bound_on_bind_one_pow_height_bound_parameters⟩ := theta_eq_zero_on_span (u := fun k : Fin c × Fin p => u k.1 k.2) (v := fun a k => v k.1 a k.2) (fun k => (hR k).2) fun _ => rfl
  obtain ⟨a, a', h⟩ := fl b c m p N ι K y τ u (fun j => to_matrix (u j) (v j)) ξ f tuple_x lower_half_digit theta_nonvanishing_bound pair_zero_eq_eq (fun a => (h_intro_68 a).1) (fun j => ⟨(hj j).1, (hj j).2.1, fun l e => (hj j).2.1
    (Matrix.det_eq_zero_of_column_eq_zero l fun s => (congrArg (v j s l / ·) e).trans (div_zero _))⟩) c1 c2 int
  rcases mono_product_construction (2 * (b + 1) ^ 5) (Fin p) (Fin c × Fin p) _ (le_trans (by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      nlinarith [Nat.mul_le_mul tuple_x pb]) (small b))
    (fun k => word_map_in_power (inj k) (by rw [Fintype.card_option, Fintype.card_fin]; omega) (small b) ((wd _ _ b).2.2 (hR k).1).2.1 ((wd _ _ b).2.2 (hR k).1).2.2) K _
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) fun k : Fin c × Fin p => v k.1 s k.2) ⟨t1, t2, fun _ _ => rfl, bound_on_bind_one_pow_height_bound_parameters⟩ with ⟨H, H0, derivation_height_bounds, e⟩ | k
  · exact absurd (fr H ((wd _ H _).1 (derivation_height_bounds.1.trans Nat.lt_two_pow_self.le) (coeff_natAbs_le_sum_bound derivation_height_bounds.2)) e) H0
  have h0 := (Height.zero_le_logHeight₁ _).trans (height_and_tower_bounds.one_2 τ i)
  exact le_of_le_default lower_half_digit (Nat.one_le_cast.2 finrank_pos) h0 (Real.log_natCast_nonneg N) (safe_pair_index K) (hC σ b tower_height_bound) h
    ((k (fun w t => .inr (a w, t)) (fun w t => .inr (a' w, t)) (fun w => (hj _).2.1) fun w => (hj _).2.1).trans (add_le_add le_rfl (geometric_bound_sequence _ K)))
    (height_and_tower_bounds.G_sum tuple_x pb h0 (Nat.cast_nonneg _) (height_and_tower_bounds.one_2 τ) fun l => residue_ring_hom_residue_ring_homomorphism b _ K τ _ _ ((hj l.1).2.2.2 l.2).2)

end derivation_frame_existence.primcodable_structure
