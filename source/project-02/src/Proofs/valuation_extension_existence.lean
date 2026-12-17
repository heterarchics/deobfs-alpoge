import Proofs.valuation_inverse_growth

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_derivation_degree.V Module IsLocalRing residue_map_valuation_evaluation Filter
open scoped Classical

namespace valuation_inverse_bounds
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [transcendence_cone_data K L]
  {W : ValuationSubring K} {f : L} {m : ℕ} {Q₀ : Fin m → place_type_measure_minkowski_constructions K L}

theorem push_rank_formula (h : has_finite_property_structure) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : counting_bound_axioms W f Q₀) (y : ∀ V : lifted_valuation L W, V.residue_field_of_lift)
    (h1 : ∀ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f → f ∈ b.ring → b.2.1 (y b.1) ≤ 1)
    (h2 : ∀ b ∈ ν.N, ∀ b' ∈ ν.N, f ∈ b.ring → b.center_subring f = b'.center_subring f → b.2.ev (y b.1) = b'.2.ev (y b'.1)) :
    ∃ x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f, ∀ V ∈ relevant_valuations_set W f, V.subgroup_map x = y V := by
  obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound, hV, hb, -⟩ := h.basic K L W hW
  have choice_lower_bound : ∀ V : lifted_valuation L W, transcendence_cone_data (ResidueField W) V.residue_field_of_lift := fun V => (hV V).1
  obtain ⟨hfin, -, -, thue_siegel_alternative_with_bad_reduction, thue_siegel_alternative_with_valuation_exponents, -⟩ := h.closure K L W hW f ν.tr
  obtain ⟨-, huniq, -, -⟩ := h.exact K L W hW f m Q₀ ν
  obtain ⟨-, ⟨c₀, t₀, D₀, E₀⟩, bound_add_diophantine_approximation_bounds_7⟩ := h.sections K L W hW f ν.tr
  have ring : ∀ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f → b.2.1 (b.1.subgroup_map f) ≤ 1 → f ∈ b.ring := fun b on e =>
    ((hb b).2 f).2.1.2 ⟨on.1, e⟩
  obtain ⟨n, hn⟩ := ((eventually_all_finite hfin).2 fun V on =>
    (eventually_in_shifted_set (φ := V.subgroup_map f) (y := y V) fun P e => h1 ⟨V, P⟩ on (ring ⟨V, P⟩ on e)).and
      (degree_eventually_grows (((hV V).2.2.1 f).1 on) (2 * V.g - 1 + ν.count_in_N V))).exists
  obtain ⟨c, norm_ratio_bound_special, sigma_embedding_s_component, pi_form_sum⟩ := bound_add_diophantine_approximation_bounds_7 c₀ c₀ n
  have pole : ∀ b : tower_solution L W, b.1 ∈ relevant_valuations_set W f → f ∉ b.center_subring f →
      b.2.ev (y b.1 / b.1.subgroup_map (c.t (b.center_subring f))) = 0 := fun b on e => by
    have := valuation_inverse_lower_bound_valuation_inverse_bounds fun s => e (gen_le_valuation_bound (.inl rfl) (ring b on s) (mem_gen_of_mem_set rfl))
    refine b.2.valuation_residue_unique ?_
    rw [map_zero, sub_zero]
    refine valuation_strict_bound_residue_map_valuation_evaluation (b.1.valuation_eq_one_iff_unit_map_nonzero.2 (c.unit b on)) ?_ (mem_bounded_iff_valuation_bound.1 (hn _ on).1 b.2)
    rw [← c.closed b on, pi_form_sum, E₀ _ on, Finsupp.add_apply]
    omega
  obtain ⟨x, hx, hx'⟩ := h.lift K L W hW f m Q₀ ν c ∅ (fun _ e => e.elim) (fun _ _ _ _ e => e.elim)
    (fun V on _ => by rw [pi_form_sum, E₀ _ on]; exact (hn V on).2) y ⟨fun V on => by
      rw [pi_form_sum, E₀ _ on]
      exact frame_rank_monotone (le_add_of_nonneg_left (negPart_nonneg _)) (hn V on).1, fun b b' on h_valid_index e => by
      by_cases s : f ∈ b.center_subring f
      · by_cases ne : b = b'
        · rw [ne]
        have t1 : c.t (b.center_subring f) = 1 := by rw [norm_ratio_bound_special, t₀, ite_eq_left s, one_zpow, mul_one]
        rw [← e, t1, lifted_valuation.red_one_eq_one, lifted_valuation.red_one_eq_one, div_one, div_one]
        exact h2 b (huniq b b' on h_valid_index e ne).1 b' (huniq b' b h_valid_index on e.symm (Ne.symm ne)).1
          ((h.valuation_subring_set K L W hW f ν.tr _ (hb b).1).2.2.1 s) e
      · rw [pole b on s, pole b' h_valid_index (e ▸ s)]⟩
  refine ⟨x, (thue_siegel_alternative_with_valuation_exponents x).2 ⟨(thue_siegel_alternative_with_bad_reduction x).2 fun Q e => ?_, fun V on => (hx' V on).1⟩, fun V on => (hx' V on).2⟩
  simpa [sigma_embedding_s_component, D₀, valuation_inverse_zero e] using mem_bounded_iff_valuation_bound.1 hx Q

theorem valuation_ideal_sheaf_data (h : has_finite_property_structure) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : counting_bound_axioms W f Q₀) (b : tower_solution L W)
    (on : b.1 ∈ relevant_valuations_set W f) (off : b ∉ ν.N) (Q : place_type_measure_minkowski_constructions K L) (hQ : center_subring W f (core_K_indexed W Q) = b.center_subring f) (u : L)
    (hu : u ∈ b.center_subring f) (o : b.2.to_fin_conversion (b.1.subgroup_map u) = 1) (z : Q.1 u < 1) :
    (∃ c : tangent_data W f, c.D = scaled_y0 Q ∧ c.E b.1 = scaled_y0 b.2 ∧ ∀ V ≠ b.1, c.E V = 0) ∧ Q.to_fin_conversion u = 1 ∧
      ∀ Q' : place_type_measure_minkowski_constructions K L, center_subring W f (core_K_indexed W Q') = b.center_subring f → Q'.1 u < 1 → Q' = Q := by
  obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound, hV, hb, hs⟩ := h.basic K L W hW
  have choice_lower_bound : ∀ V : lifted_valuation L W, transcendence_cone_data (ResidueField W) V.residue_field_of_lift := fun V => (hV V).1
  obtain ⟨-, huniq, total_coeff_degree, -⟩ := h.exact K L W hW f m Q₀ ν
  have only : ∀ b' : tower_solution L W, b'.1 ∈ relevant_valuations_set W f → b'.center_subring f = b.center_subring f → b' = b := fun b' h_valid_index e =>
    by_contra fun ne => off (huniq b b' on h_valid_index e.symm (Ne.symm ne)).1
  have poly_f : b.1.subgroup_map u ≠ 0 := fun e => by simp [e, place_type_measure_minkowski_constructions.to_fin_conversion] at o
  have v1 := b.1.valuation_eq_one_iff_unit_map_nonzero.1 poly_f
  have u0 : u ≠ 0 := fun e => poly_f (e ▸ b.1.extend_valuation_zero)
  let c : tangent_data W f :=
    { t := fun O => if O = b.center_subring f then u⁻¹ else 1
      D := (monomial_weight K u).filter fun Q' => center_subring W f (core_K_indexed W Q') = b.center_subring f
      E := Pi.single b.1 (scaled_y0 b.2)
      unit := fun b' h_valid_index => by
        split_ifs with e
        · rw [only b' h_valid_index e, map_inv₀, v1, inv_one]
        · exact map_one _
      lifted_polynomial := fun Q' => by
        rw [Finsupp.filter_apply, valuation_of_element]
        split_ifs <;> simp [place_type_measure_minkowski_constructions.to_fin_conversion]
      closed := fun b' h_valid_index => by
        split_ifs with e
        · rw [only b' h_valid_index e, Pi.single_eq_same, Finsupp.single_eq_same, b.1.red_inv_val_eq_one v1, ← o]
          simp [place_type_measure_minkowski_constructions.to_fin_conversion]
        · rw [lifted_valuation.red_one_eq_one, show b'.2.to_fin_conversion 1 = 0 by simp [place_type_measure_minkowski_constructions.to_fin_conversion], neg_zero]
          obtain ⟨V, P⟩ := b
          obtain ⟨V', P'⟩ := b'
          by_cases s : V' = V
          · subst s
            rw [Pi.single_eq_same]
            exact Finsupp.single_eq_of_ne fun e' : P' = P => e (by rw [e'])
          · rw [Pi.single_eq_of_ne s]
            rfl }
  have sigma_embedding_s_component : ∀ Q', c.D Q' = if center_subring W f (core_K_indexed W Q') = b.center_subring f then Q'.to_fin_conversion u else 0 := fun Q' => by
    rw [← valuation_of_element]; rfl
  have c1 : c.E b.1 = scaled_y0 b.2 := by simp only [c, Pi.single_eq_same]
  have c0 : ∀ V ≠ b.1, c.E V = 0 := fun V ne => Pi.single_eq_of_ne ne _
  have deg : c.D.degree = 1 := by
    rw [total_coeff_degree c, finsum_eq_single _ b.1 fun V ne => by simp [c0 V ne], c1]
    simp [on]
  have key : ∀ Q' : place_type_measure_minkowski_constructions K L, center_subring W f (core_K_indexed W Q') = b.center_subring f → Q'.1 u < 1 → scaled_y0 Q' = c.D := fun Q' e z' =>
    finsupp_antisymm_of_le_degree (fun R => by
      rw [sigma_embedding_s_component, Finsupp.single_apply]
      split_ifs with e1 e2 e2
      · exact e1 ▸ (Q'.valuation_of_over_prime_positive u0).2 z'
      · exact (e2 (e1 ▸ e)).elim
      · exact (R.valuation_le_one_implies_int_val_nonneg u).2 (((hs R).2 u).2.1.1
          ((h.valuation_subring_set K L W hW f ν.tr _ (hs R).1).2.2.1 (e2 ▸ hu))).1
      · rfl) (by rw [deg, Finsupp.degree_single])
  refine ⟨⟨c, (key Q hQ z).symm, c1, c0⟩, ?_, fun Q' e z' => ?_⟩
  · have := sigma_embedding_s_component Q
    rwa [← key Q hQ z, Finsupp.single_eq_same, ite_eq_left hQ, eq_comm] at this
  · exact Finsupp.single_left_injective one_ne_zero ((key Q' e z').trans (key Q hQ z).symm)

theorem frame_K_of_other_place (h : has_finite_property_structure) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : counting_bound_axioms W f Q₀) (b : tower_solution L W)
    (on : b.1 ∈ relevant_valuations_set W f) (off : b ∉ ν.N) (Q : place_type_measure_minkowski_constructions K L) (hQ : center_subring W f (core_K_indexed W Q) = b.center_subring f) :
    ∃ u ∈ b.center_subring f, b.2.to_fin_conversion (b.1.subgroup_map u) = 1 ∧ Q.1 u < 1 := by
  obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound, hV, hb, hs⟩ := h.basic K L W hW
  have choice_lower_bound : ∀ V : lifted_valuation L W, transcendence_cone_data (ResidueField W) V.residue_field_of_lift := fun V => (hV V).1
  have hfin := (h.closure K L W hW f ν.tr).1
  obtain ⟨-, huniq, -, -⟩ := h.exact K L W hW f m Q₀ ν
  obtain ⟨cone_witt_cond, ⟨c₀, -, -, E₀⟩, bound_add_diophantine_approximation_bounds_7⟩ := h.sections K L W hW f ν.tr
  obtain ⟨n, hn⟩ := ((eventually_all_finite hfin).2 fun V on =>
    degree_eventually_grows (((hV V).2.2.1 f).1 on) (2 * V.g + 1 + ν.count_in_N V)).exists
  obtain ⟨c, -, -, pi_form_sum⟩ := bound_add_diophantine_approximation_bounds_7 c₀ c₀ n
  have hd : ∀ V ∈ relevant_valuations_set W f, 2 * V.g + 1 + ν.count_in_N V ≤ (c.E V).degree := fun V on => by
    rw [pi_form_sum, E₀ _ on]; exact hn V on
  obtain ⟨y, hy, parameter_y_at_least_one, residual_vector⟩ := exists_point_with_bounded_evaluation h.construct_jacket_instance (c.E b.1) (fiber_of_p ν.N b.1) (P := b.2) (mt fiber_preimage_membership.1 off)
    (le_trans (add_le_add_right (primes_fiber_cardinality ν b.1) _) (hd _ on))
  have zero : ∀ b' ∈ ν.N, b'.2.ev ((Pi.single b.1 y : ∀ V : lifted_valuation L W, V.residue_field_of_lift) b'.1 / b'.1.subgroup_map (c.t (b'.center_subring f))) = 0 := by
    obtain ⟨V, P⟩ := b
    rintro ⟨V', P'⟩ hN
    by_cases s : V' = V
    · subst s
      rw [Pi.single_eq_same]
      refine P'.valuation_residue_unique ?_
      rw [map_zero, sub_zero]
      refine valuation_strict_bound_residue_map_valuation_evaluation (V'.valuation_eq_one_iff_unit_map_nonzero.2 (c.unit ⟨V', P'⟩ on)) ?_ (residual_vector P' (fiber_preimage_membership.2 hN))
      exact (sub_one_lt _).trans_eq (c.closed ⟨V', P'⟩ on)
    · rw [Pi.single_eq_of_ne s]
      exact P'.valuation_residue_unique (by simp)
  obtain ⟨x, hx, hx'⟩ := h.lift K L W hW f m Q₀ ν c ∅ (fun _ e => e.elim) (fun _ _ _ _ e => e.elim)
    (fun V on _ => le_trans (by omega) (hd V on)) (Pi.single b.1 y) ⟨fun V _ => by
      by_cases s : V = b.1
      · subst s
        rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne s]
        exact zero_mem _, fun b₁ b₂ order_bound h_support_bound_2 e => by
      by_cases ne : b₁ = b₂
      · rw [ne]
      · rw [zero _ (huniq _ _ order_bound h_support_bound_2 e ne).1, zero _ (huniq _ _ h_support_bound_2 order_bound e.symm (Ne.symm ne)).1]⟩
  have mem : x / c.t (b.center_subring f) ∈ b.center_subring f :=
    ((cone_witt_cond c).2 x hx fun V on => (hx' V on).1).1 _ (hb b).1 ((hb b).2 f).1
  generalize hu : x / c.t (b.center_subring f) = u at mem
  have o : b.2.1 (b.1.subgroup_map u) = WithZero.exp (-1) := by
    rw [← hu, b.1.red_div (hx' _ on).1 (c.unit b on), (hx' _ on).2, Pi.single_eq_same, map_div₀, parameter_y_at_least_one,
      b.2.v_factors_through_W (b.1.valuation_eq_one_iff_unit_map_nonzero.2 (c.unit b on)), ← c.closed b on, ← WithZero.exp_sub, sub_sub_cancel_left]
  have lw := h.valuation_subring_set K L W hW f ν.tr _ (hb b).1
  have h_scaled_construction : u ∈ b.1.V := (((hb b).2 u).2.1.1 (lw.2.2.1 mem)).1
  obtain ⟨q_bracket_bound, pm_identity⟩ := ((hs Q).2 u).2.2.1 (((lw.2.2.2.2.2.2.2.1 _ (hs Q).1).1 hQ.symm u mem).2
    (((hb b).2 u).2.2.2 ⟨h_scaled_construction, transcendental_valuation_approximation.uniformizer_valuation_lt_one.2 o.le⟩))
  have scaled_height : Q.ev u ∈ W := (W.valuation_le_one_iff _).1 pm_identity.le
  refine ⟨u - algebraMap K L (Q.ev u), sub_mem mem (algebraMap_mem_2 scaled_height), ?_, Q.valuation_sub_algebra_map_lt_one q_bracket_bound⟩
  rw [b.1.red_sub h_scaled_construction ((b.1.above _).2 scaled_height), b.1.extend_valuation_algebra_map ⟨_, scaled_height⟩,
    (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 pm_identity), map_zero, sub_zero, valuation_component_from_exp_value o, neg_neg]

end valuation_inverse_bounds

theorem main_theorem_instantiation (h : has_finite_property_structure) : surjective_pair_condition := by
  intro K L _ _ _ _ _ _ W hW f m Q₀ ν
  refine ⟨valuation_inverse_bounds.push_rank_formula h hW ν, fun b on off Q hQ =>
    ⟨?_, fun u hu o z => (valuation_inverse_bounds.valuation_ideal_sheaf_data h hW ν b on off Q hQ u hu o z).2⟩⟩
  obtain ⟨u, hu, o, z⟩ := valuation_inverse_bounds.frame_K_of_other_place h hW ν b on off Q hQ
  exact (valuation_inverse_bounds.valuation_ideal_sheaf_data h hW ν b on off Q hQ u hu o z).1

end bounded_height_framework.filter_structure_shift_lift_convexity
