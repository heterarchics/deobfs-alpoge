module
public import Auxiliary.indicator_negation_zero

@[expose] public section

namespace cone_color_count
open Finset
set_option linter.unusedSectionVars false

variable {K V W X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype W]
  [DecidableEq W] [Inhabited W] [Fintype X] [Fintype Y] {φ : indexed_function K V → ℝ}

def up (f : V → W) (T : (V → X) → K) (z : W → X) : K := T fun v => z (f v)

lemma multiplicative_submultiplicative.ext' (h : multiplicative_submultiplicative φ) (f : V → W) (σ : W → V) (hσ : ∀ v, σ (f v) = v) (B : indexed_function K W → ℝ)
    (sl2_triple_module_conversion : B 1 = 1) (homogeneous_approximation : ∀ S T, B (S * T) = B S * B T)
    (q_expansion_image_ball : ∀ (T : indexed_function K V) S, approximation_data_structure_inner_product_convergence (up f T.f) S.f → φ T ≤ B S) :
    ∃ φ' : indexed_function K W → ℝ, multiplicative_submultiplicative φ' ∧ (∀ S, 0 < B S → φ' S ≤ B S) ∧
      ∀ T : indexed_function K V, φ T ≤ φ' (mk_indexed_function (up f T.f)) := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : indexed_function K W → ℝ, ∀ U, ψ U = sSup {r | ∃ (T : indexed_function K V) (S : indexed_function K W),
      0 < B S ∧ approximation_data_structure_inner_product_convergence (up f T.f) (U * S).f ∧ r = φ T / B S} := ⟨_, fun _ => rfl⟩
  have coeff_lift_surjective : ∀ U S : indexed_function K W, (U * S).f = of_product U.f S.f := fun _ _ => rfl
  have of : ∀ z, (1 : indexed_function K W).f z = 1 := fun _ => rfl
  have valuation_maximal_ideal_adjoin : 0 < B 1 := sl2_triple_module_conversion ▸ one_pos
  have e0 : ∀ U : indexed_function K W, approximation_data_structure_inner_product_convergence (up f (mk_indexed_function (0 : (V → Empty) → K)).f) (U * 1).f :=
    fun _ => ⟨0, fun x => (x default).elim⟩
  have hi : ∀ U (T : indexed_function K V) S, 0 < B S → approximation_data_structure_inner_product_convergence (up f T.f) (U * S).f → φ T / B S ≤ ψ U := by
    intro U T S hS hT
    rw [hψ]
    refine le_csSup ⟨B U, ?_⟩ ⟨T, S, hS, hT, rfl⟩
    rintro _ ⟨T, S, hS, hT, rfl⟩
    rw [div_le_iff₀ hS, ← homogeneous_approximation]
    exact q_expansion_image_ball T _ hT
  have lo : ∀ U c, (∀ (T : indexed_function K V) S, 0 < B S → approximation_data_structure_inner_product_convergence (up f T.f) (U * S).f → φ T / B S ≤ c) →
      ψ U ≤ c := by
    intro U c H
    rw [hψ]
    exact csSup_le ⟨_, _, 1, valuation_maximal_ideal_adjoin, e0 U, rfl⟩ fun _ ⟨T, S, hS, hT, e⟩ => e ▸ H T S hS hT
  have nn : ∀ U, 0 ≤ ψ U := fun U => (div_nonneg (h.s_nonneg _) valuation_maximal_ideal_adjoin.le).trans (hi U _ 1 valuation_maximal_ideal_adjoin (e0 U))
  have z0 : ∀ T : indexed_function K V, (∀ x, T.f x = 0) → φ T = 0 := by
    rintro ⟨X, F⟩ hF
    obtain rfl : F = 0 := funext hF
    exact h.zero X
  have hG : subadditive_monotone_functional ψ := by
    refine ⟨fun U U' hU => lo _ _ fun T S hS hT =>
        hi _ T S hS (hT.trans (approximation_data_structure_inner_product_convergence.mul hU (approximation_data_structure_inner_product_convergence.norm_self_le S.f))),
      fun X _ F G => lo _ _ fun T S hS hT => ?_,
      fun X _ => le_antisymm (lo _ _ fun T S hS hT => ?_) (nn _)⟩
    · obtain ⟨A, hA⟩ := hT
      rcases isEmpty_or_nonempty T.X with hX | ⟨⟨x0⟩⟩
      · rw [z0 T fun x => isEmptyElim (x default), zero_div]
        exact add_nonneg (nn _) (nn _)
      let c := fun F' (x : V → T.X) =>
        ∑ y, (∏ w, A w (if f (σ w) = w then x (σ w) else x0) (y w)) * of_product F' S.f y
      have cr : ∀ F', approximation_data_structure_inner_product_convergence (up f (mk_indexed_function (c F')).f) (mk_indexed_function F' * S).f := fun F' =>
        ⟨fun w t => A w (if f (σ w) = w then t else x0), fun z => by
          simp only [up, c]
          exact sum_congr rfl fun y _ => congrArg (· * _) (prod_congr rfl fun w _ => by
            split_ifs with hw <;> simp [hw])⟩
      have eT : T.f = c F + c G := funext fun x => by
        have := hA fun w => if f (σ w) = w then x (σ w) else x0
        simp [up, hσ, c, coeff_lift_surjective, of_product, add_mul, mul_add, sum_add_distrib] at this ⊢
        exact this
      have := div_le_div_of_nonneg_right (h.add T.X (c F) (c G)) hS.le
      rw [← eT, add_div] at this
      exact this.trans (add_le_add (hi _ _ S hS (cr F)) (hi _ _ S hS (cr G)))
    · obtain ⟨A, hA⟩ := hT
      rw [z0 T fun x => by simpa [up, hσ, coeff_lift_surjective, mk_indexed_function, of_product] using hA fun w => x (σ w), zero_div]
  obtain ⟨φ', hφ', hR⟩ := hG.q0_pow_2b_minus_1 (le_antisymm
      (lo 1 1 fun T S hS hT => by
        rw [div_le_iff₀ hS, one_mul]; simpa [homogeneous_approximation, sl2_triple_module_conversion] using q_expansion_image_ball T _ hT)
      (by simpa [h.one, sl2_triple_module_conversion] using
        hi 1 1 1 valuation_maximal_ideal_adjoin (approximation_data_structure_inner_product_convergence.sub' (fun _ _ => ((), ())) fun _ => (mul_one _).symm)))
    {r | (∃ S, 0 < B S ∧ r = (1, S, B S, 1)) ∨ ∃ T : indexed_function K V, r = (φ T, 1, 1, mk_indexed_function (up f T.f))} (by
      rintro _ (⟨S, hS, rfl⟩ | ⟨T, rfl⟩) U <;> dsimp only <;> rw [one_mul (ψ _)]
      · refine lo _ _ fun T S' hS' hT => ?_
        have := hi (1 * U) T (S' * S) (homogeneous_approximation S' S ▸ mul_pos hS' hS)
          (hT.trans (approximation_data_structure_inner_product_convergence.sub' (fun _ p => (((), p.1.2), p.2, p.1.1)) fun x => by
            simp only [coeff_lift_surjective, of, of_product]; ring))
        rwa [homogeneous_approximation, ← div_div, div_le_iff₀' hS] at this
      · rcases (h.s_nonneg T).eq_or_lt with h0 | h0
        · simp [← h0, nn]
        rw [← le_div_iff₀' h0]
        refine lo _ _ fun T' S hS hT => ?_
        rw [le_div_iff₀' h0, mul_div_assoc', ← h.mul]
        exact hi _ (T * T') S hS ((approximation_data_structure_inner_product_convergence.mul (approximation_data_structure_inner_product_convergence.norm_self_le (up f T.f)) hT).trans
          (approximation_data_structure_inner_product_convergence.sub' (fun _ p => ((p.1, p.2.1.2), p.2.2)) fun x => by
            simp only [coeff_lift_surjective, of, mk_indexed_function, of_product]; ring)))
  exact ⟨φ', hφ', fun S hS => by simpa [hφ'.one] using hR _ (.inl ⟨S, hS, rfl⟩),
    fun T => by simpa [hφ'.one] using hR _ (.inr ⟨T, rfl⟩)⟩

def push (σ : W → V) (T : (W → X) → K) (z : V → W → X) : K := T fun w => z (σ w) w

lemma approximation_data_structure_inner_product_convergence.push (σ : W → V) {S : (W → X) → K} {T : (W → Y) → K} (h : approximation_data_structure_inner_product_convergence S T) :
    approximation_data_structure_inner_product_convergence (push σ S) (push σ T) := by
  classical
  obtain ⟨A, hA⟩ := h
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨residual_vector⟩⟩
  · exact ⟨0, fun z => by simp [cone_color_count.push, hA]⟩
  refine ⟨fun v ξ t => ∏ w, if σ w = v then A w (ξ w) (t w) else of_submodule (t w = residual_vector), fun z => ?_⟩
  rw [cone_color_count.push, hA]
  refine Fintype.sum_of_injective (fun y v w => if σ w = v then y w else residual_vector)
    (fun y y' e => funext fun w => by simpa using congr_fun (congr_fun e (σ w)) w) _ _
    (fun η hη => ?_) fun y => ?_
  · obtain ⟨v, w, boolean_component_weight, hw⟩ : ∃ v w, σ w ≠ v ∧ η v w ≠ residual_vector := by
      by_contra! hc
      exact hη ⟨fun w => η (σ w) w, by ext v w; by_cases boolean_component_weight : σ w = v <;> simp_all⟩
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ v)
      (prod_eq_zero (mem_univ w) (by simp [boolean_component_weight, hw]))) _
  · beta_reduce
    rw [prod_comm]
    congr 1
    · refine prod_congr rfl fun w _ =>
        ((Fintype.prod_eq_single (σ w) fun v boolean_component_weight => ?_).trans (by simp)).symm
      simp [Ne.symm boolean_component_weight]
    · simp [cone_color_count.push]

theorem multiplicative_submultiplicative.matrix_patch (h : multiplicative_submultiplicative φ) (f : V → W) {n : ℕ} (hn : 0 < n) (σ : ℕ → W → V)
    (hσ : ∀ ω v, σ ω (f v) = v) : ∃ φ' : indexed_function K W → ℝ, multiplicative_submultiplicative φ' ∧
      (∀ T : indexed_function K V, φ T ≤ φ' (mk_indexed_function fun z : W → T.X => T.f fun v => z (f v))) ∧
      (∀ u v, d φ' (f u) (f v) = d φ u v) ∧
      ∀ a b, n * d φ' a b ≤ ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) := by
  obtain ⟨B, hB⟩ : ∃ B : indexed_function K W → ℝ, ∀ S, B S =
      (∏ ω ∈ range n, φ (mk_indexed_function (push (σ ω) S.f))) ^ (n : ℝ)⁻¹ := ⟨_, fun _ => rfl⟩
  have p1 : ∀ s : W → V, φ (mk_indexed_function (push s (1 : indexed_function K W).f)) = 1 := fun s =>
    le_antisymm (h.multiplicative_single_eval_upper_bound default fun _ => 1) (h.one_le_of_nonzero_T _ (fun _ _ => ()) one_ne_zero)
  obtain ⟨φ', hφ', hle, hT⟩ := h.ext' f (σ 0) (hσ 0) B (by simp [hB, p1])
    (fun S T => by
      rw [hB, hB, hB, ← Real.mul_rpow (prod_nonneg fun _ _ => h.s_nonneg _)
        (prod_nonneg fun _ _ => h.s_nonneg _), ← prod_mul_distrib]
      refine congrArg (· ^ _) (prod_congr rfl fun ω _ => ?_)
      rw [← h.mul']
      exact le_antisymm (h.comp_2 (fun _ z => (fun w => (z w).1, fun w => (z w).2)) fun _ => rfl)
        (h.comp_2 (fun _ z w => (z.1 w, z.2 w)) fun _ => rfl))
    fun T S hT => by
      rw [hB, Real.le_rpow_inv_iff_of_pos (h.s_nonneg _) (prod_nonneg fun _ _ => h.s_nonneg _)
        (Nat.cast_pos.2 hn), Real.rpow_natCast]
      simpa using prod_le_prod₀ (s := range n) (fun _ _ => h.s_nonneg T) fun ω _ =>
          (h.comp_2 (fun _ t _ => t) fun x => by
            simp [push, up, hσ]).trans (h.lift_to_power (approximation_data_structure_inner_product_convergence.push (σ ω) hT))
  refine ⟨φ', hφ', hT, (and_iff_right_of_imp fun reduction_maps_element_into_image u v => le_antisymm ?_ ?_).2 fun a b => ?_⟩
  · simpa [hσ, hn] using reduction_maps_element_into_image (f u) (f v)
  · exact rpow_le_iff_le ((h.phi_on_bool_equals_two_pow_g u v v).symm.trans_le
      ((hT _).trans_eq (hφ'.phi_on_bool_equals_two_pow_g (f u) (f v) (f v))))
  have pos : 0 < B (mk_indexed_function (witt_vector_equality_test K Bool a b b)) := hB _ ▸ Real.rpow_pos_of_pos (prod_pos fun ω _ =>
    one_pos.trans_le (h.one_le_of_nonzero_T _ default (by simp [push, witt_vector_equality_test]))) _
  have := ((hle _ pos).trans_eq (hB _)).trans
    (Real.rpow_le_rpow (prod_nonneg fun _ _ => h.s_nonneg _)
      (prod_le_prod₀ (fun _ _ => h.s_nonneg _) fun ω _ =>
        (congrArg (φ ∘ mk_indexed_function) (by ext z; simp only [push, witt_vector_equality_test, and_self, indicator_delta_left])).trans_le
          (h.objective_function (X := Bool) (r := 1) (by simp) (σ ω a) (σ ω b)
            (fun (y : W → Bool) i => of_submodule (y a = i)) fun y i => of_submodule (i = y b))) (by positivity))
  simp only [one_mul, hφ'.phi_on_bool_equals_two_pow_g, ← Real.rpow_sum_of_pos two_pos,
    ← Real.rpow_mul two_pos.le] at this
  rw [← le_div_iff₀' (Nat.cast_pos.2 hn), div_eq_mul_inv]
  exact rpow_le_iff_le this

lemma multiplicative_submultiplicative.sum_split_if_inequality (h : multiplicative_submultiplicative φ) {k k' n : ℕ} (h1 : k ≤ k') (h2 : k' ≤ n) (a b x : V) :
    ∑ ω ∈ range n, d φ (if ω < k then a else x) (if ω < k' then b else x) =
      k * d φ a b + (k' - k) * d φ x b := by
  have e : ∀ ω, d φ (if ω < k then a else x) (if ω < k' then b else x) =
      (if ω < k then d φ a b else 0) + (if k ≤ ω ∧ ω < k' then d φ x b else 0) := fun ω => by
    split_ifs <;> simp_all [h.distance_self_zero_cone_color_count] <;> omega
  simp only [e, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [show (range n).filter (· < k) = range k by ext; simp; omega,
    show (range n).filter (fun ω => k ≤ ω ∧ ω < k') = Ico k k' by ext; simp; omega]
  simp [Nat.cast_sub h1]

end cone_color_count
