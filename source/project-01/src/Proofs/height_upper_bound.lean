import Proofs.modular_form_differentiability
import Proofs.number_theoretic_transfer
import Proofs.diophantine_approximation_growth

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.extended_scheme_height_properties
open bounded_height_framework_2.gaussian_theta_transformations Matrix Complex

variable {g M : ℕ}

theorem divisibility_2M_iff_parity (hM : 0 < M) (a : ℤ) (c : ℕ) :
    (2 * M : ℤ) ∣ 4 * (c : ℤ) - M * a ↔ M ∣ 4 * c ∧ ((4 * c / M % 2 : ℕ) : ℤ) = a % 2 := by
  have hz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have key : ∀ t : ℕ, 4 * c = M * t → ((2 * M : ℤ) ∣ 4 * (c : ℤ) - M * a ↔ ((4 * c / M % 2 : ℕ) : ℤ) = a % 2) := by
    intro t ht
    have h1 : 4 * (c : ℤ) - M * a = M * (t - a) := by
      have : (4 * c : ℤ) = M * t := by exact_mod_cast ht
      rw [this]; ring
    rw [h1, ht, Nat.mul_div_cancel_left _ hM, mul_comm (2 : ℤ), mul_dvd_mul_iff_left hz]
    omega
  constructor
  · intro h
    have hd : M ∣ 4 * c := by
      obtain ⟨r, hr⟩ := h
      exact Int.natCast_dvd_natCast.1 ⟨a + 2 * r, by push_cast; linear_combination hr⟩
    obtain ⟨t, ht⟩ := hd
    exact ⟨⟨t, ht⟩, (key t ht).1 h⟩
  · rintro ⟨⟨t, ht⟩, h⟩
    exact (key t ht).2 h

theorem predicate_equivalence_on_covering_set (hM : 0 < M) (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M)) : valid_partition_condition_matrix_quadratic_form_bounds T ↔ number_theoretic_transfer.covering_set_property T := by
  classical
  constructor
  · intro h
    refine ⟨finset_card_four_pow_g h, fun a => ?_⟩
    obtain ⟨c, hc, e⟩ := h.2.2.2 (show (fun i => (a i % 2).toNat) ∈ {e : fin_g_coproduct g → ℕ | ∀ i, e i < 2} from
      fun i => by show (a i % 2).toNat < 2; omega)
    refine ⟨c, hc, fun i => (divisibility_2M_iff_parity hM _ _).2 ⟨h.1 c hc i, ?_⟩⟩
    have : 4 * (c i : ℕ) / M % 2 = (a i % 2).toNat := congrFun e i
    rw [this]; omega
  · rintro ⟨hc, h⟩
    choose s hs nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat using fun e : fin_g_coproduct g → Fin 2 => h fun i => ((e i : ℕ) : ℤ)
    have h1 : ∀ e i, M ∣ 4 * (s e i : ℕ) := fun e i => ((divisibility_2M_iff_parity hM _ _).1 (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat e i)).1
    have h2 : ∀ e i, 4 * (s e i : ℕ) / M % 2 = e i := fun e i => by
      have : ((4 * (s e i : ℕ) / M % 2 : ℕ) : ℤ) = ((e i : ℕ) : ℤ) % 2 := ((divisibility_2M_iff_parity hM _ _).1 (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat e i)).2
      have := (e i).2
      omega
    have hinj : Function.Injective s := fun e e' he => funext fun i => Fin.ext (by rw [← h2, ← h2, he])
    have h_zero_locus_prop : Finset.univ.image s = T := by
      refine Finset.eq_of_subset_of_card_le (fun c hc' => ?_) ?_
      · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hc'
        exact hs e
      · rw [Finset.card_image_of_injective _ hinj, hc]
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum]
        rw [pow_add, ← mul_pow]; rfl
    have hsurj : ∀ c ∈ T, ∃ e, s e = c := fun c hc' => by
      rw [← h_zero_locus_prop] at hc'
      obtain ⟨e, -, he⟩ := Finset.mem_image.1 hc'
      exact ⟨e, he⟩
    refine ⟨fun c hc' => ?_, fun c _ i => Nat.mod_lt _ two_pos, fun c hc' d hd hcd => ?_, fun e he => ?_⟩
    · obtain ⟨e, rfl⟩ := hsurj c hc'
      exact h1 e
    · obtain ⟨e, rfl⟩ := hsurj c hc'
      obtain ⟨e', rfl⟩ := hsurj d hd
      rw [show e = e' from funext fun i => Fin.ext (by rw [← h2, ← h2]; exact congrFun hcd i)]
    · exact ⟨s fun i => ⟨e i, he i⟩, hs _, funext fun i => h2 _ i⟩

theorem existence_of_tower_family (hA : index_type_main) : number_theoretic_transfer.covering_set_existence_property := fun g =>
  let ⟨M₀, h0, h⟩ := index_type_main_implies_uniform_property hA g
  ⟨M₀, h0, fun M hM d => ⟨_, h M hM d, fun T => membership_iff_valid_partition.trans (predicate_equivalence_on_covering_set hM T)⟩⟩

theorem symmetric_tau_power_decay [NeZero M] {τ : valuation_ring_structure g} (hτ : τ.IsSymm) (i : extended_index_type_sieve_bilinear_intersection_axioms g M) :
    ∃ n : ℕ, rational_theta_series M τ i = ex (1 / (8 * M ^ 2)) ^ n * matrix_quadratic_forms_2.evaluate_quadratic_form M τ (negation_equiv i) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  refine ⟨4 * (∑ j, (i (.inr j) : ℕ) * (i (.inl j) : ℕ) + ∑ j, ((negation_equiv i).1 j : ℕ) * ((negation_equiv i).2 j : ℕ)), ?_⟩
  rw [coefficient_sum_formula, theta_series_zero_linear_term, theta_function_gaussian_sum_identities.gaussian_sum_decomposition_theta_function_gaussian_sum_identities hτ, matrix_quadratic_forms_2.evaluate_quadratic_form, ring_automorphism_lifting.K.relation_data_fast_growing_bounds_algebraic, theta_function_gaussian_sum_identities.linear_map_rounding_identity,
    theta_function_gaussian_sum_identities.first_proj_rounding_eq_normalized, zero_add, zero_add, ← mul_assoc, ← mul_assoc, sigma_ratio, ex, ex, ring_automorphism_lifting.K.ex, ring_automorphism_lifting.K.ex,
    ← exp_nat_mul, ← exp_add, ← exp_add, dotProduct_add]
  have e : theta_function_gaussian_sum_identities.first_component_normalized M (negation_equiv i) ⬝ᵥ theta_function_gaussian_sum_identities.second_component_normalized M (negation_equiv i) =
      ((∑ j, ((negation_equiv i).1 j : ℕ) * ((negation_equiv i).2 j : ℕ) : ℕ) : ℂ) / M ^ 2 := by
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [theta_function_gaussian_sum_identities.first_component_normalized, theta_function_gaussian_sum_identities.second_component_normalized]; field_simp
  rw [e]
  generalize (∑ j, (i (.inr j) : ℕ) * (i (.inl j) : ℕ) : ℕ) = S
  generalize (∑ j, ((negation_equiv i).1 j : ℕ) * ((negation_equiv i).2 j : ℕ) : ℕ) = R
  congr 2
  push_cast; field_simp; ring

theorem log_height_upper_bound_unconditional : number_theoretic_transfer.log_height_upper_bound_number_theoretic_transfer := by
  intro g
  obtain ⟨M₀, B, h0, -, h⟩ := iterated_growth_bounds.diophantine_property_holds_iterated_growth_bounds g
  refine ⟨M₀, Nat.pos_of_ne_zero h0, fun M hM hd => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨A, hA⟩ := h M hM.ne' hd
  refine ⟨A, B, fun τ k _ c₀ y ⟨hτ, _, hζ, _⟩ hc₀ hy => ?_⟩
  choose n hn using fun i => symmetric_tau_power_decay (M := M) hτ.1 i
  let ζ : k := ⟨_, hζ⟩
  have hζ1 : ζ ^ (8 * M ^ 2) = 1 := by
    refine Subtype.ext ?_
    show ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1
    rw [← zpow_natCast, ← exp_integer_power]
    refine Eq.trans ?_ (exp_int_one 1)
    congr 1
    push_cast; field_simp
  have hb := hA k ⟨τ, algebraMap k ℂ, fun c => y (negation_equiv.symm c) / ζ ^ n (negation_equiv.symm c), hτ, ⟨ζ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, ring_automorphism_lifting.K.ex, ← exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, rational_theta_series M τ c₀, hc₀, funext fun c => by
      obtain ⟨i, rfl⟩ := negation_equiv.surjective c
      have h1 : algebraMap k ℂ (y i) = rational_theta_series M τ i / rational_theta_series M τ c₀ := hy i
      have h2 : algebraMap k ℂ ζ = ex (1 / (8 * M ^ 2)) := rfl
      have h3 := exp_complex_nonzero (1 / (8 * M ^ 2))
      simp only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply, map_div₀, map_pow, h1, h2,
        smul_eq_mul]
      rw [hn i]
      generalize ex (1 / (8 * M ^ 2)) = w at h3 ⊢
      field_simp⟩
  have he : Height.logHeight (fun c : derivation_rank_kernel_structure g M => y (negation_equiv.symm c) / ζ ^ n (negation_equiv.symm c)) =
      Height.logHeight y := by
    rw [← Height.logHeight_comp_equiv (negation_equiv (g := g) (M := M)).symm y]
    refine matrix_quadratic_forms_2.logHeight_eq_of_absVal_eq fun v c => ?_
    have ratio_le_sum_cross : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (by positivity : 8 * M ^ 2 ≠ 0)).1
      (by rw [← map_pow, hζ1, map_one])
    rw [map_div₀, map_pow, ratio_le_sum_cross, one_pow, div_one]
    rfl
  rw [← he]
  exact_mod_cast hb

end matrix_quadratic_form_bounds.extended_scheme_height_properties
