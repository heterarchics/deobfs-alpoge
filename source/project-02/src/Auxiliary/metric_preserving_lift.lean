module
public import Auxiliary.false_prop_cast_zero

@[expose] public section

namespace cone_color_count
open Finset
set_option linter.unusedSectionVars false

variable {K V W X Y : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype W]
  [DecidableEq W] [Inhabited W] [Fintype X] [Fintype Y] {φ : poly_functional K V → ℝ}

def up (f : V → W) (T : (V → X) → K) (z : W → X) : K := T fun v => z (f v)

lemma multiplicative_submultiplicative.ext' (h : multiplicative_submultiplicative φ) (f : V → W) (σ : W → V) (hσ : ∀ v, σ (f v) = v) (B : poly_functional K W → ℝ)
    (sl2_triple_module_conversion : B 1 = 1) (homogeneous_approximation : ∀ S T, B (S * T) = B S * B T)
    (q_expansion_image_ball : ∀ (T : poly_functional K V) S, approximation_data_structure_inner_product_convergence (up f T.f) S.f → φ T ≤ B S) :
    ∃ φ' : poly_functional K W → ℝ, multiplicative_submultiplicative φ' ∧ (∀ S, 0 < B S → φ' S ≤ B S) ∧
      ∀ T : poly_functional K V, φ T ≤ φ' (pairwise_sup_bound (up f T.f)) := by
  let E : poly_functional K W → Set ℝ := fun U =>
    {r | ∃ (T : poly_functional K V) (S : poly_functional K W), 0 < B S ∧ approximation_data_structure_inner_product_convergence (up f T.f) (add_params U.f S.f) ∧ r = φ T / B S}
  have hi : ∀ U (T : poly_functional K V) S, 0 < B S → approximation_data_structure_inner_product_convergence (up f T.f) (add_params U.f S.f) → φ T ≤ sSup (E U) * B S :=
    fun U T S hS R => by
      rw [← div_le_iff₀ hS]
      refine le_csSup ⟨B U, ?_⟩ ⟨T, S, hS, R, rfl⟩
      rintro _ ⟨T, S, hS, R, rfl⟩
      rw [div_le_iff₀ hS, ← homogeneous_approximation]; exact q_expansion_image_ball T (U * S) R
  have z0 : ∀ U : poly_functional K W, approximation_data_structure_inner_product_convergence (up f (0 : (V → Empty) → K)) (add_params U.f (1 : poly_functional K W).f) := fun U =>
    ⟨0, fun x => (x default).elim⟩
  have lo : ∀ U b, (∀ (T : poly_functional K V) S, 0 < B S → approximation_data_structure_inner_product_convergence (up f T.f) (add_params U.f S.f) → φ T ≤ b * B S) →
      sSup (E U) ≤ b := fun U b H => csSup_le ⟨_, pairwise_sup_bound _, 1, by simp [sl2_triple_module_conversion], z0 U, rfl⟩ (by
    rintro _ ⟨T, S, hS, R, rfl⟩; rw [div_le_iff₀ hS]; exact H T S hS R)
  have nn : ∀ U, 0 ≤ sSup (E U) := fun U => by
    simpa [sl2_triple_module_conversion, h.zero] using hi U (pairwise_sup_bound _) 1 (by simp [sl2_triple_module_conversion]) (z0 U)
  have hψ : subadditive_monotone_functional fun U => sSup (E U) := ⟨fun S T H => lo _ _ fun T' S' hS R =>
      hi T T' S' hS (R.trans (H.mul (approximation_data_structure_inner_product_convergence.id_2 _))),
    fun X _ F G => lo _ _ fun T S hS ⟨A, hA⟩ => by
      rcases isEmpty_or_nonempty T.X with e | ⟨⟨x0⟩⟩
      · have : T = pairwise_sup_bound (0 : (V → T.X) → K) := congrArg pairwise_sup_bound (Subsingleton.elim T.f 0)
        rw [this, h.zero]; exact mul_nonneg (add_nonneg (nn _) (nn _)) hS.le
      let c : ((W → X) → K) → (V → T.X) → K := fun F x => ∑ y : W → X × S.X,
        (∏ v, A v (if f (σ v) = v then x (σ v) else x0) (y v)) * add_params F S.f y
      have hc : ∀ F, approximation_data_structure_inner_product_convergence (up f (c F)) (add_params F S.f) := fun F =>
        ⟨fun v s => A v (if f (σ v) = v then s else x0), fun x => sum_congr rfl fun y _ => by
          congr 1; refine prod_congr rfl fun v _ => ?_
          by_cases q : f (σ v) = v <;> simp [q]⟩
      have : T = pairwise_sup_bound (c F + c G) := congrArg pairwise_sup_bound (funext fun x => by
        have := hA fun v => if f (σ v) = v then x (σ v) else x0
        simp only [up, hσ, if_true] at this
        rw [this]; simp [c, add_params, add_mul, mul_add, sum_add_distrib])
      have a := h.add _ (c F) (c G)
      rw [← this] at a
      linarith [hi (pairwise_sup_bound F) (pairwise_sup_bound (c F)) S hS (hc F), hi (pairwise_sup_bound G) (pairwise_sup_bound (c G)) S hS (hc G)],
    fun X _ => le_antisymm (lo _ _ fun T S hS ⟨A, hA⟩ => by
      have : T = pairwise_sup_bound (0 : (V → T.X) → K) := congrArg pairwise_sup_bound (funext fun x => by
        simpa [up, hσ, add_params] using hA fun v => x (σ v))
      rw [this, h.zero, zero_mul]) (nn _)⟩
  obtain ⟨φ', h', H⟩ := hψ.span_scaled_image (le_antisymm (lo _ _ fun T S hS R => by
      simpa [homogeneous_approximation, sl2_triple_module_conversion] using q_expansion_image_ball T (1 * S) R) (by
      simpa [sl2_triple_module_conversion, h.one] using hi 1 1 1 (by simp [sl2_triple_module_conversion])
        (approximation_data_structure_inner_product_convergence.sub' (fun _ _ => ((), ())) fun _ => (mul_one _).symm)))
    ({r | ∃ S, 0 < B S ∧ r = (1, S, B S, 1)} ∪ {r | ∃ T, r = (φ T, 1, 1, pairwise_sup_bound (up f T.f))}) (by
      rintro _ (⟨S, hS, rfl⟩ | ⟨T, rfl⟩) U
      · rw [one_mul]
        refine lo _ _ fun T S' hS' R => (hi (1 * U) T (S * S') (by rw [homogeneous_approximation]; positivity) (R.trans
          (approximation_data_structure_inner_product_convergence.sub' (S := add_params (add_params S.f U.f) S'.f) (T := add_params (add_params (1 : poly_functional K W).f U.f) (add_params S.f S'.f))
          (fun _ s => (((), s.1.2), s.1.1, s.2)) fun x => by
            show _ * _ * _ = 1 * _ * (_ * _); ring))).trans (le_of_eq ?_)
        rw [homogeneous_approximation]; ring
      · rw [one_mul]
        rcases (h.nonneg_order_subring T).eq_or_lt with h0 | h0
        · simpa [← h0] using nn _
        simp only
        rw [← le_div_iff₀' h0]
        refine lo _ _ fun T' S hS R => ?_
        rw [div_mul_eq_mul_div, le_div_iff₀' h0, ← h.mul]
        exact hi (pairwise_sup_bound (up f T.f) * U) (T * T') S hS (((approximation_data_structure_inner_product_convergence.id_2 (up f T.f)).mul R).trans
          (approximation_data_structure_inner_product_convergence.sub' (S := add_params (up f T.f) (add_params (add_params (1 : poly_functional K W).f U.f) S.f))
          (T := add_params (add_params (up f T.f) U.f) S.f) (fun _ s => ((s.1, s.2.1.2), s.2.2)) fun x => by
            show _ * (1 * _ * _) = _ * _ * _; ring)))
  exact ⟨φ', h', fun S hS => by simpa [h'.one] using H _ (Or.inl ⟨S, hS, rfl⟩),
    fun T => by simpa [h'.one] using H _ (Or.inr ⟨T, rfl⟩)⟩

def push (σ : W → V) (T : (W → X) → K) (z : V → W → X) : K := T fun w => z (σ w) w

lemma approximation_data_structure_inner_product_convergence.push (σ : W → V) {S : (W → X) → K} {T : (W → Y) → K} (h : approximation_data_structure_inner_product_convergence S T) :
    approximation_data_structure_inner_product_convergence (push σ S) (push σ T) := by
  obtain ⟨A, hA⟩ := h
  rcases isEmpty_or_nonempty Y with e | ⟨⟨residual_vector⟩⟩
  · exact ⟨0, fun x => by simp [cone_color_count.push, hA]⟩
  refine ⟨fun v s t => ∏ w, if σ w = v then A w (s w) (t w) else is_unit_of_is_unit_submodule (t w = residual_vector), fun x => ?_⟩
  simp only [cone_color_count.push, hA]
  refine Fintype.sum_of_injective (fun η v w => if σ w = v then η w else residual_vector)
    (fun a b e => funext fun w => by simpa using congrFun (congrFun e (σ w)) w) _ _
    (fun y hy => by_contra fun hc => hy ⟨fun w => y (σ w) w, funext fun v => funext fun w => ?_⟩)
    fun η => ?_
  · have := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (left_ne_zero_of_mul hc) v (mem_univ _)) w
      (mem_univ _)
    by_cases q : σ w = v
    · simp [q]
    · simp only [q, if_false] at this ⊢
      exact (by_contra fun e => this (indicator_of_false e) : y v w = residual_vector).symm
  · rw [prod_comm]
    simp only [if_true]
    congr 1
    refine prod_congr rfl fun w _ => ?_
    rw [Fintype.prod_eq_single (σ w) fun v frame_derivative_formula => by simp [frame_derivative_formula.symm]]; simp

theorem multiplicative_submultiplicative.matrix_patch (h : multiplicative_submultiplicative φ) (f : V → W) {n : ℕ} (hn : 0 < n) (σ : ℕ → W → V)
    (hσ : ∀ ω v, σ ω (f v) = v) : ∃ φ' : poly_functional K W → ℝ, multiplicative_submultiplicative φ' ∧
      (∀ T : poly_functional K V, φ T ≤ φ' (pairwise_sup_bound fun z : W → T.X => T.f fun v => z (f v))) ∧
      (∀ u v, d φ' (f u) (f v) = d φ u v) ∧
      ∀ a b, n * d φ' a b ≤ ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨φ', h', H1, H2⟩ := h.ext' f (σ 0) (hσ 0)
    (fun S => (∏ ω ∈ range n, φ (pairwise_sup_bound (push (σ ω) S.f))) ^ (n:ℝ)⁻¹)
    (by rw [prod_eq_one (f := fun ω => φ (pairwise_sup_bound (push (σ ω) (1 : poly_functional K W).f))) fun ω _ =>
          le_antisymm (h.subset_U default fun _ => 1)
          (h.lam_ge_1 _ (fun _ _ => ()) one_ne_zero), Real.one_rpow])
    (fun S T => by
      rw [← Real.mul_rpow (prod_nonneg fun _ _ => h.nonneg_order_subring _) (prod_nonneg fun _ _ => h.nonneg_order_subring _),
        ← prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun ω _ => ?_
      rw [← h.mul']
      exact le_antisymm (h.sub_2 (S := push _ (add_params S.f T.f))
        (fun _ s => (fun w => (s w).1, fun w => (s w).2)) fun _ => rfl)
        (h.sub_2 (T := push _ (add_params S.f T.f)) (fun _ s w => (s.1 w, s.2 w)) fun _ => rfl))
    fun T S R => by
      rw [Real.le_rpow_inv_iff_of_pos (h.nonneg_order_subring _) (prod_nonneg fun _ _ => h.nonneg_order_subring _) n0,
        Real.rpow_natCast]
      refine le_trans (by simp) (prod_le_prod₀ (f := fun _ => φ T) (fun _ _ => h.nonneg_order_subring _)
        fun ω _ => le_trans ?_ (h.residue_map_abbrev (R.push (σ ω))))
      exact h.sub_2 (S := T.f) (fun _ s _ => s) fun x => by simp [push, up, hσ]
  have key : ∀ a b, n * d φ' a b ≤ ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) := fun a b => by
    have := H1 (pairwise_sup_bound (teichm_ller_lift K Bool a b b)) (Real.rpow_pos_of_pos (prod_pos fun ω _ => one_pos.trans_le
      (h.lam_ge_1 _ (fun _ _ => true) (by simp [push, teichm_ller_lift]))) _)
    rw [Real.le_rpow_inv_iff_of_pos (h'.nonneg_order_subring _) (prod_nonneg fun _ _ => h.nonneg_order_subring _) n0,
      h'.phi_bool_eq_two_pow_g, ← Real.rpow_mul two_pos.le, mul_comm] at this
    refine rpow_le_iff_le (this.trans ?_)
    rw [Real.rpow_sum_of_pos two_pos]
    refine prod_le_prod₀ (fun _ _ => h.nonneg_order_subring _) fun ω _ => ?_
    have := h.objective_function (X := Bool) (r := 1) (by simp) (σ ω a) (σ ω b)
      (fun (s : W → Bool) i => is_unit_of_is_unit_submodule (s a = i)) fun s i => is_unit_of_is_unit_submodule (i = s b)
    simp only [sum_ite_eq_left, one_mul] at this
    exact le_trans (h.sub_2 (fun _ s => s) fun x => by simp [push, teichm_ller_lift]) this
  refine ⟨φ', h', H2, fun u v => le_antisymm (le_of_mul_le_mul_left ((key ..).trans ?_) n0)
    (rpow_le_iff_le ?_), key⟩
  · simp [hσ]
  · rw [d, d, ← h.phi_bool_eq_two_pow_g, ← h'.phi_bool_eq_two_pow_g]; exact H2 (pairwise_sup_bound (teichm_ller_lift K Bool u v v))

lemma multiplicative_submultiplicative.sum_split_if_lt (h : multiplicative_submultiplicative φ) {k k' n : ℕ} (h1 : k ≤ k') (h2 : k' ≤ n) (a b x : V) :
    ∑ ω ∈ range n, d φ (if ω < k then a else x) (if ω < k' then b else x) =
      k * d φ a b + (k' - k) * d φ x b := by
  have c : ∀ k ≤ n, ∑ ω ∈ range n, (if ω < k then (1:ℝ) else 0) = k := fun k hk => by
    rw [sum_boole, show (range n).filter (· < k) = range k by ext; simp; omega, card_range]
  rw [← c k (h1.trans h2), ← c k' h2, ← sum_sub_distrib, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs <;> simp [h.d_self_eq_zero]; omega

end cone_color_count
