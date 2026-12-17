module

public import Proofs.affine_transform_sums
public import Proofs.support_integral_bounds

@[expose] public section

namespace spectral_character_approximation.prime_sum_bounded_measurable

open Real MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

structure bilinear_form_structure (Φ : (G → ℝ → ℝ) → (G → ℝ → ℝ) → ℝ) : Prop where
  sum_left : ∀ {ι : Type} (s : Finset ι) (f : ι → G → ℝ → ℝ) (g : G → ℝ → ℝ),
    (∀ i ∈ s, chain_and_tails_property (f i)) → chain_and_tails_property g → Φ (∑ i ∈ s, f i) g = ∑ i ∈ s, Φ (f i) g
  sum_right : ∀ {ι : Type} (s : Finset ι) (f : G → ℝ → ℝ) (g : ι → G → ℝ → ℝ),
    chain_and_tails_property f → (∀ i ∈ s, chain_and_tails_property (g i)) → Φ f (∑ i ∈ s, g i) = ∑ i ∈ s, Φ f (g i)
  smul_left : ∀ (c : ℝ) (f g : G → ℝ → ℝ), Φ (c • f) g = c * Φ f g
  smul_right : ∀ (c : ℝ) (f g : G → ℝ → ℝ), Φ f (c • g) = c * Φ f g

theorem is_bilinear (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) : bilinear_form_structure (explicit_prime_sum sh K0 T) :=
  ⟨fun s f _ hf hg => pairing_finset_sum_first_arg sh K0 T s f hf hg,
    fun s _ g hf hg => pairing_finset_sum_second_arg sh K0 T s hf g hg,
    pairing_smul_first_arg sh K0 T, pairing_smul_second_arg sh K0 T⟩

theorem product_form_is_bilinear (T : ℝ) :
    bilinear_form_structure (fun f g : G → ℝ → ℝ => weighted_integral_sum_spectral_character_approximation T f * top_val T g) := by
  refine ⟨fun s f g hf _ => ?_, fun s f g _ hg => ?_, fun c f g => ?_, fun c f g => ?_⟩
  · simp only [transform_additive_finset T s f hf, Finset.sum_mul]
  · simp only [transform2_additive_finset T s g hg, Finset.mul_sum]
  · simp only [transform_smul_prime_sum_bounded_measurable, mul_assoc]
  · simp only [transform2_smul]
    ring

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def average_over_f (X : F → G → ℝ → ℝ) : G → ℝ → ℝ :=
  (Fintype.card F : ℝ)⁻¹ • ∑ u, X u

noncomputable def affine_combination_sum (e : ι → F) (X : ι → F → G → ℝ → ℝ) (index_map_fin2_to_fin7 : F × F) : G → ℝ → ℝ :=
  ∑ i, X i (index_map_fin2_to_fin7.1 * e i + index_map_fin2_to_fin7.2)

noncomputable def normalized_double_sum (Φ : F × F → ℝ) : ℝ :=
  ((Fintype.card F : ℝ)⁻¹) ^ 2 * ∑ index_map_fin2_to_fin7, Φ index_map_fin2_to_fin7

theorem variance_decomposition_identity {Φ : (G → ℝ → ℝ) → (G → ℝ → ℝ) → ℝ} (hΦ : bilinear_form_structure Φ) (e : ι → F)
    (he : Function.Injective e) (X : ι → F → G → ℝ → ℝ) (hX : ∀ i u, chain_and_tails_property (X i u)) :
    normalized_double_sum (fun index_map_fin2_to_fin7 => Φ (affine_combination_sum e X index_map_fin2_to_fin7) (affine_combination_sum e X index_map_fin2_to_fin7)) =
      Φ (∑ i, average_over_f (X i)) (∑ i, average_over_f (X i)) - ∑ i, Φ (average_over_f (X i)) (average_over_f (X i)) +
        ∑ i, (Fintype.card F : ℝ)⁻¹ * ∑ u, Φ (X i u) (X i u) := by
  classical
  set c : ℝ := (Fintype.card F : ℝ) with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact_mod_cast Fintype.card_ne_zero
  have hY : ∀ index_map_fin2_to_fin7 : F × F, ∀ i, chain_and_tails_property (X i (index_map_fin2_to_fin7.1 * e i + index_map_fin2_to_fin7.2)) := fun index_map_fin2_to_fin7 i => hX _ _
  have hm : ∀ i, chain_and_tails_property (average_over_f (X i)) := fun i =>
    (bounded_measurable_finsum Finset.univ (X i) fun u _ => hX i u).smul _
  have exp_nilpotent_intertiner : ∀ index_map_fin2_to_fin7 : F × F, Φ (affine_combination_sum e X index_map_fin2_to_fin7) (affine_combination_sum e X index_map_fin2_to_fin7) =
      ∑ i, ∑ j, Φ (X i (index_map_fin2_to_fin7.1 * e i + index_map_fin2_to_fin7.2)) (X j (index_map_fin2_to_fin7.1 * e j + index_map_fin2_to_fin7.2)) := by
    intro index_map_fin2_to_fin7
    unfold affine_combination_sum
    rw [hΦ.sum_left _ _ _ (fun i _ => hY index_map_fin2_to_fin7 i) (bounded_measurable_finsum _ _ fun j _ => hY index_map_fin2_to_fin7 j)]
    exact Finset.sum_congr rfl fun i _ =>
      hΦ.sum_right _ _ _ (hY index_map_fin2_to_fin7 i) (fun j _ => hY index_map_fin2_to_fin7 j)
  have hmm : ∀ i j, Φ (average_over_f (X i)) (average_over_f (X j)) =
      c⁻¹ * c⁻¹ * ∑ u, ∑ v, Φ (X i u) (X j v) := by
    intro i j
    unfold average_over_f
    rw [hΦ.smul_left, hΦ.smul_right,
      hΦ.sum_left _ _ _ (fun u _ => hX i u) (bounded_measurable_finsum _ _ fun v _ => hX j v),
      Finset.sum_congr rfl fun u _ =>
        hΦ.sum_right Finset.univ (X i u) (X j) (hX i u) fun v _ => hX j v]
    ring
  have hsum : Φ (∑ i, average_over_f (X i)) (∑ i, average_over_f (X i)) =
      ∑ i, ∑ j, Φ (average_over_f (X i)) (average_over_f (X j)) := by
    rw [hΦ.sum_left _ _ _ (fun i _ => hm i) (bounded_measurable_finsum _ _ fun j _ => hm j)]
    exact Finset.sum_congr rfl fun i _ => hΦ.sum_right _ _ _ (hm i) (fun j _ => hm j)
  unfold normalized_double_sum
  simp only [exp_nilpotent_intertiner]
  rw [double_sum_affine_decomposition e he (fun i j u v => Φ (X i u) (X j v)), hsum]
  simp only [hmm]
  conv_lhs => rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [Finset.mul_sum]
  have key : ∀ j, c⁻¹ ^ 2 * (if i = j then c * ∑ u, Φ (X i u) (X i u)
      else ∑ u, ∑ v, Φ (X i u) (X j v)) =
      c⁻¹ * c⁻¹ * ∑ u, ∑ v, Φ (X i u) (X j v) +
        (if i = j then c⁻¹ * ∑ u, Φ (X i u) (X i u) -
          c⁻¹ * c⁻¹ * ∑ u, ∑ v, Φ (X i u) (X j v) else 0) := by
    intro j
    split_ifs
    · field_simp
      ring
    · ring
  rw [Finset.sum_congr rfl fun j _ => key j]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem support_value_interval_bound {X : F → G → ℝ → ℝ} {A w : ℝ}
    (hA : ∀ u τ v, X u τ v ≠ 0 → A ≤ v ∧ v < A + w) (τ : G) (v : ℝ)
    (h : average_over_f X τ v ≠ 0) : A ≤ v ∧ v < A + w := by
  have h' : ∑ u, X u τ v ≠ 0 := by
    intro h0
    apply h
    simp [average_over_f, Finset.sum_apply, h0]
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  exact hA u τ v hu

theorem sum_decomposition_additivity (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (e : ι → F)
    (he : Function.Injective e) (X : ι → F → G → ℝ → ℝ) (hX : ∀ i u, chain_and_tails_property (X i u)) {w : ℝ}
    (hw : w ≤ Real.log 2)
    (hA : ∀ i, ∃ A : ℝ, ∀ u τ v, X i u τ v ≠ 0 → A ≤ v ∧ v < A + w) :
    normalized_double_sum (fun index_map_fin2_to_fin7 => spectral_character_approximation.prime_expansion_integral sh K0 T (affine_combination_sum e X index_map_fin2_to_fin7)) =
      spectral_character_approximation.prime_expansion_integral sh K0 T (∑ i, average_over_f (X i)) := by
  simp only [prime_sum_self_eq]
  rw [variance_decomposition_identity (is_bilinear sh K0 T) e he X hX]
  have h1 : ∀ i, explicit_prime_sum sh K0 T (average_over_f (X i)) (average_over_f (X i)) = 0 := fun i => by
    obtain ⟨A, hA⟩ := hA i
    exact disjoint_support_integral_zero sh T hw (support_value_interval_bound hA) (support_value_interval_bound hA)
  have h2 : ∀ i u, explicit_prime_sum sh K0 T (X i u) (X i u) = 0 := fun i u => by
    obtain ⟨A, hA⟩ := hA i
    exact disjoint_support_integral_zero sh T hw (hA u) (hA u)
  simp [h1, h2]

theorem product_subadditivity_bound (T : ℝ) (hT : 0 ≤ T) (e : ι → F) (he : Function.Injective e)
    (X : ι → F → G → ℝ → ℝ) (hX : ∀ i u, chain_and_tails_property (X i u)) (hpos : ∀ i u τ v, 0 ≤ X i u τ v) :
    normalized_double_sum (fun index_map_fin2_to_fin7 => weighted_integral_sum_spectral_character_approximation T (affine_combination_sum e X index_map_fin2_to_fin7) * top_val T (affine_combination_sum e X index_map_fin2_to_fin7)) ≤
      weighted_integral_sum_spectral_character_approximation T (∑ i, average_over_f (X i)) * top_val T (∑ i, average_over_f (X i)) +
        ∑ i, (Fintype.card F : ℝ)⁻¹ * ∑ u, weighted_integral_sum_spectral_character_approximation T (X i u) * top_val T (X i u) := by
  rw [variance_decomposition_identity (product_form_is_bilinear T) e he X hX]
  have hm : ∀ i τ v, 0 ≤ average_over_f (X i) τ v := fun i τ v => by
    simp only [average_over_f, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => hpos i u τ v)
  have hd : 0 ≤ ∑ i, weighted_integral_sum_spectral_character_approximation T (average_over_f (X i)) * top_val T (average_over_f (X i)) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ ?_
    · exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT
        fun v _ => mul_nonneg (hm i τ v) (Real.exp_pos _).le
    · exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT
        fun v _ => hm i τ v
  linarith

end spectral_character_approximation.prime_sum_bounded_measurable
