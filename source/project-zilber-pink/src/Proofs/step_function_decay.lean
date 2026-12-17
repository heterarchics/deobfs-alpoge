module

public import Proofs.decay_integrable_weight

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.decay_step_function
open valued_lattice valued_complete_lattice

variable {L : Type*} [valued_complete_lattice L]

theorem shifted_family_is_valid {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) :
    step_function_props fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := by
  have mono : ∀ a b : ℝ, (∀ i ∈ s, b ≤ β i → a ≤ β i) →
      ⨆ i ∈ s, ⨆ _ : b ≤ β i, S i ≤ ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := fun a b hab =>
    iSup₂_mono fun i hi => iSup_mono' fun hb => ⟨hab i hi hb, le_rfl⟩
  refine extreme_sandwich_implies (fun a b hab => mono a b fun _ _ hb => hab.trans hb)
    (left_limit_implies_left_continuous fun a => ?_) ?_ ?_
  · filter_upwards [(eventually_all_finset s).2 fun i _ => eventually_le_iff_le_of_nhdsLT a (β i)] with b hb
    exact mono a b fun i hi main_hypothesis_chain_two_unconditional => (hb i hi).1 main_hypothesis_chain_two_unconditional
  · filter_upwards [(eventually_all_finset s).2 fun i _ => eventually_gt_atTop (β i)] with a ha
    exact le_bot_iff.1 (iSup₂_le fun i hi => iSup_le fun h' => ((ha i hi).not_ge h').elim)
  · filter_upwards [(eventually_all_finset s).2 fun i _ => eventually_ge_atTop (-β i)] with a ha
    refine eq_top_iff.2 (h ▸ iSup₂_mono fun i hi => le_iSup_of_le ?_ le_rfl)
    linarith [ha i hi]

theorem step_indicator_decay_step_function (c : ℝ) : step_function_props (L := L) fun a => if a ≤ c then ⊤ else ⊥ := by
  simpa [iSup_eq_if] using
    shifted_family_is_valid (L := L) Finset.univ (fun _ : Unit => ⊤) (fun _ => c) (by simp)

theorem windowed_step (S : L) : step_function_props fun a : ℝ => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := by
  convert shifted_family_is_valid Finset.univ (fun b : Bool => if b then ⊤ else S) (fun b => if b then 0 else 1)
    (by simp [iSup_bool_eq]) using 1
  funext a
  by_cases h0 : a ≤ 0 <;> by_cases h1 : a ≤ 1 <;> simp [iSup_bool_eq, iSup_eq_if, h0, h1]

theorem step_translation_decay_step_function_3 (x : step_function_structure_entropy_decomposition_determinant L) (c : ℝ) : step_function_props fun a => x.step (a - c) := by
  refine step_composed_with_monotone_g_tendsto x (fun a b h => sub_le_sub_right h c)
    (fun a b hb => ⟨b + c, by linarith, by linarith⟩) (k := 2) two_pos ?_ ?_
  · exact (eventually_ge_atTop (2 * c)).mono fun a ha => by linarith
  · exact (eventually_ge_atTop (-2 * c)).mono fun a ha => by linarith

theorem step_scaling_decay_step_function_3 (x : step_function_structure_entropy_decomposition_determinant L) {t : ℝ} (ht : 0 < t) : step_function_props fun a => x.step (a / t) := by
  refine step_composed_with_monotone_g_tendsto x (fun a b h => div_le_div_of_nonneg_right h ht.le)
    (fun a b hb => ⟨b * t, (lt_div_iff₀ ht).1 hb, (mul_div_cancel_right₀ b ht.ne').ge⟩) ht
    (Eventually.of_forall fun a => le_rfl) (Eventually.of_forall fun a => (neg_div t a).le)

theorem step_ceil_affine {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_props fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉) := by
  have h_delta_prime_bound := hδ.le
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ a : ℝ, a ≤ θ + δ * ⌈(a - θ) / δ⌉ ∧ θ + δ * ⌈(a - θ) / δ⌉ < a + δ := fun a => by
    have := mul_div_cancel₀ (a - θ) hδ.ne'
    constructor <;> nlinarith [Int.le_ceil ((a - θ) / δ), Int.ceil_lt_add_one ((a - θ) / δ)]
  refine step_composed_with_monotone_g_tendsto x (fun a b h => by gcongr) (fun a b hb => ?_) (k := 2) two_pos ?_ ?_
  · refine ⟨(a + (θ + δ * (⌈(a - θ) / δ⌉ - 1))) / 2, by linarith [(extract_witness_from_existential_bounded_field_degree_framework a).2], hb.le.trans ?_⟩
    gcongr θ + δ * ?_
    exact Int.cast_le.2 (Int.le_ceil_iff.2 (by rw [lt_div_iff₀ hδ]; linarith [(extract_witness_from_existential_bounded_field_degree_framework a).2]))
  · exact (eventually_ge_atTop 0).mono fun a ha => by linarith [(extract_witness_from_existential_bounded_field_degree_framework a).1]
  · exact (eventually_ge_atTop (2 * δ)).mono fun a ha => by linarith [(extract_witness_from_existential_bounded_field_degree_framework (-a)).2]

theorem lipschitz_map_preserves_step_condition {L' : Type*} [valued_complete_lattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (boolean_component_weight : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥)
    (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_props fun a => f (x.step a) := by
  refine sandwich_implies (hf.comp_antitone x.anti) (fun a => ?_) ((step_val_has x).small_scalar_mul C)
    ((reflected_step_has x).small_scalar_mul C) (Eventually.of_forall fun a => ?_) (Eventually.of_forall fun a => ?_)
  · have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
    rw [step_eq_iInf_Iio x a, lipschitz_monotone_commutes_iInf_valued_lattice_interval_properties_3 hf boolean_component_weight (step_is_directed_downward x a)]
    exact le_iInf fun b => iInf₂_le b.1 b.2
  · simpa [hb, valued_complete_lattice.val_bot] using boolean_component_weight (x.step a) ⊥ bot_le
  · simpa only [lift_sum_formula, ht] using boolean_component_weight ⊤ (x.step (-a)) le_top

theorem step_sup_decay_step_function_3 (x y : step_function_structure_entropy_decomposition_determinant L) : step_function_props fun a => x.step a ⊔ y.step a := by
  refine sandwich_implies (fun a b h => sup_le_sup (x.anti h) (y.anti h)) (fun a => ?_)
    ((step_val_has x).add (step_val_has y)) (reflected_step_has x) (Eventually.of_forall fun a => ?_)
    (Eventually.of_forall fun a => ?_)
  · have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
    rw [step_eq_iInf_Iio x a, step_eq_iInf_Iio y a, sup_distrib_iInf_codirected (step_is_directed_downward y a)]
    refine le_iInf fun c => ?_
    rw [sup_comm, sup_distrib_iInf_codirected (step_is_directed_downward x a)]
    refine le_iInf fun b => (iInf₂_le (max b.1 c.1) (mem_Iio.2 (max_lt b.2 c.2))).trans ?_
    exact (sup_le_sup (x.anti (le_max_left _ _)) (y.anti (le_max_right _ _))).trans_eq
      (sup_comm _ _)
  · linarith [valued_lattice.val_add_modular (x.step a) (y.step a), val_nonneg_orthogonal_pair_lattice_steps_3 (x.step a ⊓ y.step a)]
  · exact sub_le_sub_left (val_monotone_orthogonal_pair_lattice_steps_3 le_sup_left) _

theorem step_inf_decay_step_function_3 (x y : step_function_structure_entropy_decomposition_determinant L) : step_function_props fun a => x.step a ⊓ y.step a := by
  refine sandwich_implies (fun a b h => inf_le_inf (x.anti h) (y.anti h)) (fun a => ?_)
    (step_val_has x) ((reflected_step_has x).add (reflected_step_has y)) (Eventually.of_forall fun a => ?_)
    (Eventually.of_forall fun a => ?_)
  · exact le_inf (le_G1 x fun b hb => (iInf₂_le b hb).trans inf_le_left)
      (le_G1 y fun b hb => (iInf₂_le b hb).trans inf_le_right)
  · exact val_monotone_orthogonal_pair_lattice_steps_3 inf_le_left
  · linarith [valued_lattice.val_add_modular (x.step (-a)) (y.step (-a)), val_le_diameter (x.step (-a) ⊔ y.step (-a))]

theorem step_function_truncation (A : ℝ) (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_props fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := by
  convert step_sup_decay_step_function_3 (.of_exists_and_bound _ (step_indicator_decay_step_function (-A))) (.of_exists_and_bound _ (step_inf_decay_step_function_3 x (.of_exists_and_bound _ (step_indicator_decay_step_function A)))) using 1
  funext a
  dsimp only
  split_ifs <;> simp

theorem step_convolution_sup_inf (x y : step_function_structure_entropy_decomposition_determinant L) :
    step_function_props fun c => ⨅ c' ∈ Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by
  have upper : ∀ c', ⨆ a, x.step a ⊓ y.step (c' - a) ≤ x.step (c' / 2) ⊔ y.step (c' / 2) :=
    fun c' => iSup_le fun a => by
      rcases le_total (c' / 2) a with h | h
      · exact (inf_le_left.trans (x.anti h)).trans le_sup_left
      · exact (inf_le_right.trans (y.anti (by linarith))).trans le_sup_right
  have lower : ∀ c', x.step (c' / 2) ⊓ y.step (c' / 2) ≤ ⨆ a, x.step a ⊓ y.step (c' - a) :=
    fun c' => le_iSup_of_le (c' / 2) (inf_le_inf_left _ (y.anti (by linarith)))
  refine step_sandwich_implies (fun a b h => biInf_mono fun c' hc => hc.trans_le h)
    (fun c => le_iInf₂ fun c' hc => (iInf₂_le ((c' + c) / 2) (by simp at hc ⊢; linarith)).trans
      (iInf₂_le c' (by simp at hc ⊢; linarith)))
    (step_function_structure_entropy_decomposition_determinant.of_exists_and_bound _ (step_sup_decay_step_function_3 x y)) (step_function_structure_entropy_decomposition_determinant.of_exists_and_bound _ (step_inf_decay_step_function_3 x y)) (k := 4) four_pos ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with c hc
    exact (iInf₂_le (c / 2) (show c / 2 < c by linarith)).trans ((upper _).trans_eq (by ring_nf))
  · filter_upwards [eventually_ge_atTop 0] with a ha
    refine le_iInf₂ fun c' hc => (inf_le_inf (x.anti ?_) (y.anti ?_)).trans (lower c') <;>
      linarith [mem_Iio.1 hc]

theorem step_monotone_reparam {φ : ℝ → ℝ} (mono : Monotone φ) (x : step_function_structure_entropy_decomposition_determinant L) :
    left_continuous_from_below fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b := by
  intro a
  beta_reduce
  set T := ⨅ a' ∈ Iio a, ⨆ b ∈ {b | a' ≤ φ b}, x.step b
  have key : ∀ d, φ d < a → T ≤ ⨆ b ∈ {b | (φ d + a) / 2 ≤ φ b}, x.step b := fun d hd =>
    iInf₂_le ((φ d + a) / 2) (mem_Iio.2 (by linarith))
  have strict_fderiv_matrix_exp : ∀ d, φ d < a → T ≤ x.step d := fun d hd => (key d hd).trans <| iSup₂_le fun b hb =>
    x.anti (le_of_not_gt fun h => by linarith [mono h.le, show (φ d + a) / 2 ≤ φ b from hb])
  set D := {b | φ b < a}
  by_cases kernel_nonzero : D.Nonempty
  swap
  · refine le_top.trans (x.top.ge.trans (iSup_le fun b => le_iSup₂_of_le b ?_ le_rfl))
    exact show a ≤ φ b from not_lt.1 fun h => kernel_nonzero ⟨b, h⟩
  by_cases hbdd : BddAbove D
  swap
  · refine (le_iInf fun B => ?_).trans (x.bot.le.trans bot_le)
    obtain ⟨d, hd, h_l1_norm_height⟩ := not_bddAbove_iff.1 hbdd B
    exact (strict_fderiv_matrix_exp d hd).trans (x.anti h_l1_norm_height.le)
  by_cases h3 : φ (sSup D) < a
  · refine (key _ h3).trans (iSup₂_le fun b hb => le_iSup₂_of_le b ?_ le_rfl)
    refine show a ≤ φ b from not_lt.1 fun h => ?_
    linarith [mono (le_csSup hbdd h), show (φ (sSup D) + a) / 2 ≤ φ b from hb]
  · refine (le_G1 x fun B hB => ?_).trans (le_iSup₂_of_le (sSup D) (not_lt.1 h3) le_rfl)
    obtain ⟨d, hd, h_l1_norm_height⟩ := exists_lt_of_lt_csSup kernel_nonzero hB
    exact (strict_fderiv_matrix_exp d hd).trans (x.anti h_l1_norm_height.le)

theorem compose_step_condition {φ : ℝ → ℝ} (mono : Monotone φ) {C : ℝ} (function_growth_bounds : ∀ a, |φ a| ≤ C * (1 + |a|))
    (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_props fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (function_growth_bounds 0)
  have hk : (0 : ℝ) < 2 * (C + 1) := by linarith
  have bound : ∀ a, 0 ≤ a → φ (a / (2 * (C + 1))) ≤ C + a / 2 ∧
      -(C + a / 2) ≤ φ (-(a / (2 * (C + 1)))) := fun a ha => by
    have hq := div_nonneg ha hk.le
    have e : a / (2 * (C + 1)) * (C + 1) = a / 2 := by field_simp
    have h1 := abs_le.1 (function_growth_bounds (a / (2 * (C + 1))))
    have h2 := abs_le.1 (function_growth_bounds (-(a / (2 * (C + 1)))))
    rw [abs_neg, abs_of_nonneg hq] at h2
    rw [abs_of_nonneg hq] at h1
    constructor <;> nlinarith
  refine step_sandwich_implies (fun a b h => biSup_mono fun c hc => le_trans h hc) (step_monotone_reparam mono x)
    x x hk ?_ ?_
  · filter_upwards [eventually_gt_atTop (2 * C)] with a ha
    refine iSup₂_le fun b hb => x.anti (le_of_not_gt fun h => ?_)
    linarith [mono h.le, (bound a (by linarith)).1, show a ≤ φ b from hb]
  · filter_upwards [eventually_gt_atTop (2 * C)] with a ha
    refine le_iSup₂_of_le (-(a / (2 * (C + 1)))) ?_ le_rfl
    linarith [(bound a (by linarith)).2]

end entropy_decomposition_determinant.decay_step_function
