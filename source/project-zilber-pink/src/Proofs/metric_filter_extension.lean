module

public import Proofs.weighted_bound_extension
public import Proofs.entropy_valuation_convexity

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace valuation_class_entropy_decomposition_determinant_3
variable {P : Type} (F : valuation_class_entropy_decomposition_determinant_3 P)

def filter_satisfies_on_option (O : Option growth_class_entropy_decomposition_determinant_3) (F : valuation_class_entropy_decomposition_determinant_3 P) : Prop := ∀ O' ∈ O, F.cell_lifting_data O'

private theorem filter_satisfies_on_option.preimage_2 {Q : Type} {O : Option growth_class_entropy_decomposition_determinant_3} {F : valuation_class_entropy_decomposition_determinant_3 P} (hF : F.filter_satisfies_on_option O)
    (f : Q → P) : (F.preimage_2 f).filter_satisfies_on_option O :=
  fun O' h => cell_lifting_data.preimage_2 (hF O' h) f

private theorem exists_extension_with_weighted_distance_bound {Z Ω : Type} [Fintype Ω] {O : Option growth_class_entropy_decomposition_determinant_3} (hF : F.filter_satisfies_on_option O)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : valuation_class_entropy_decomposition_determinant_3 (P ⊕ Z), G.filter_satisfies_on_option O ∧ G.preimage_2 Sum.inl = F ∧
      ∀ a b, G.d a b ≤ ∑ ω, w ω * F.d (Sum.elim id (σ ω) a) (Sum.elim id (σ ω) b) := by
  obtain ⟨G, hG, h_option_equiv_eq, hle⟩ : ∃ G : valuation_class_entropy_decomposition_determinant_3 (P ⊕ Z), G.filter_satisfies_on_option O ∧ G.preimage_2 Sum.inl = F ∧
      ∀ x, G.val x ≤ ∑ ω, w ω * (F.preimage_2 (Sum.elim id (σ ω))).val x := by
    cases O with
    | none => exact (F.existence_of_dominating_function_entropy_valuation_growth w hw hw1 σ).imp fun _ h => ⟨by simp [filter_satisfies_on_option], h⟩
    | some O => exact (F.exists_extension_with_weighted_bound O (hF O rfl) w hw hw1 σ).imp fun _ h =>
        ⟨fun _ e => by cases e; exact h.1, h.2⟩
  refine ⟨G, hG, h_option_equiv_eq, fun a b =>
    (div_le_div_of_nonneg_right (hle _) (Real.log_nonneg one_le_two)).trans_eq ?_⟩
  rw [sum_div]
  exact sum_congr rfl fun ω _ => (mul_div_assoc _ _ _).trans (congrArg (w ω * ·) (F.pullback_distance_simp _ a b))

private noncomputable def threshold_select_pair (N : ℕ) (ω : Fin N) (z : P × P × ℝ) : P :=
  if ω.val < ⌈z.2.2 * N⌉₊ then z.2.1 else z.1

private theorem weight_nnratio {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s : ℝ, r ≤ s ∧ s ≤ r + 1 / N ∧ ∀ a b : ℝ,
      ∑ ω : Fin N, (1 / N : ℝ) * (if ω.val < ⌈r * N⌉₊ then a else b) = s * a + (1 - s) * b := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hk : ⌈r * N⌉₊ ≤ N := Nat.ceil_le.2 (by nlinarith [hr.2])
  refine ⟨⌈r * N⌉₊ / N, ?_, ?_, fun a b => ?_⟩
  · rw [le_div_iff₀ hN']; exact Nat.le_ceil _
  · rw [div_le_iff₀ hN', add_mul, one_div_mul_cancel hN'.ne']
    exact (Nat.ceil_lt_add_one (by nlinarith [hr.1])).le
  · rw [← mul_sum, sum_ite, sum_const, sum_const,
      Nat.eq_sub_of_add_eq' (card_filter_add_card_filter_not _), Fin.card_filter_val_lt,
      card_univ, Fintype.card_fin, min_eq_right hk, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hk]
    field_simp

private def lift_to_extended_index : P ⊕ P × P × ℝ → P := Sum.elim id Prod.fst

private noncomputable def aux_diameter_fn : P ⊕ P × P × ℝ → ℝ := Sum.elim 0 fun z => F.d z.1 z.2.1

private theorem distance_via_elimination_bounded (N : ℕ) (ω : Fin N) (a : P ⊕ P × P × ℝ) :
    F.d (lift_to_extended_index a) (Sum.elim id (threshold_select_pair N ω) a) ≤ F.aux_diameter_fn a := by
  rcases a with p | z <;> simp [lift_to_extended_index, aux_diameter_fn, threshold_select_pair, F.distance_self_zero_cone_color_count]
  split_ifs <;> simp [F.distance_self_zero_cone_color_count, F.d_is_nonneg]

private theorem exists_extension_with_triple_bound {O : Option growth_class_entropy_decomposition_determinant_3} (hF : F.filter_satisfies_on_option O) {N : ℕ}
    (hN : 0 < N) :
    ∃ G : valuation_class_entropy_decomposition_determinant_3 (P ⊕ P × P × ℝ), G.filter_satisfies_on_option O ∧ G.preimage_2 Sum.inl = F ∧
      (∀ a b, G.d a b ≤ F.aux_diameter_fn a + F.d (lift_to_extended_index a) (lift_to_extended_index b) + F.aux_diameter_fn b) ∧
      ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        G.d (.inl p) (.inr (p, q, r)) ≤ (r + 1 / N) * F.d p q ∧
          G.d (.inr (p, q, r)) (.inl q) ≤ (1 - r) * F.d p q := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsum : ∑ _ω : Fin N, (1 / N : ℝ) = 1 := by
    simp [hN'.ne']
  obtain ⟨G, hG, h_option_equiv_eq, h_log_height_bound_11⟩ :=
    F.exists_extension_with_weighted_distance_bound hF (fun _ : Fin N => (1 / N : ℝ)) (fun _ => by positivity) hsum (threshold_select_pair N)
  refine ⟨G, hG, h_option_equiv_eq, fun a b => (h_log_height_bound_11 a b).trans ?_, fun p q r hr => ?_⟩
  · refine (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq
      (by rw [← sum_mul, hsum, one_mul])
    have h1 := F.distance_via_elimination_bounded N ω a
    rw [F.distance_symmetric_cone_color_count] at h1
    linarith [F.distance_via_elimination_bounded N ω b,
      F.distance_triangle_inequality_entropy_valuation_growth (Sum.elim id (threshold_select_pair N ω) a) (lift_to_extended_index a) (Sum.elim id (threshold_select_pair N ω) b),
      F.distance_triangle_inequality_entropy_valuation_growth (lift_to_extended_index a) (lift_to_extended_index b) (Sum.elim id (threshold_select_pair N ω) b)]
  obtain ⟨s, hrs, hsr, hs⟩ := weight_nnratio hN hr
  have hd := F.d_is_nonneg p q
  refine ⟨(h_log_height_bound_11 _ _).trans ?_, (h_log_height_bound_11 _ _).trans ?_⟩ <;>
    simp only [Sum.elim_inl, Sum.elim_inr, id_eq, threshold_select_pair, apply_ite (F.d p), apply_ite F.d,
      ite_apply, hs, F.distance_self_zero_cone_color_count, mul_zero, add_zero, zero_add]
  exacts [mul_le_mul_of_nonneg_right hsr hd, mul_le_mul_of_nonneg_right (by linarith) hd]

theorem exists_exact_extension (O : Option growth_class_entropy_decomposition_determinant_3) (hF : F.filter_satisfies_on_option O) :
    ∃ G : valuation_class_entropy_decomposition_determinant_3 (P ⊕ P × P × ℝ), G.filter_satisfies_on_option O ∧ G.preimage_2 Sum.inl = F ∧
      ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      G.d (.inl p) (.inr (p, q, r)) = r * F.d p q ∧
        G.d (.inr (p, q, r)) (.inl q) = (1 - r) * F.d p q := by
  choose G hG h_option_equiv_eq approx_comap_prop h_choose_10 using
    fun n : ℕ => F.exists_extension_with_triple_bound hF (by omega : 0 < n + 1)
  obtain ⟨L, hL, h_support_finite_3⟩ :=
    ultrafilter_limit_of_bounded_family (hyperfilter ℕ) G fun a b => ⟨_, .of_forall fun n => approx_comap_prop n a b⟩
  have h_val_bound_11 : L.preimage_2 Sum.inl = F := valuation_class_entropy_decomposition_determinant_3.ext <| funext fun x =>
    tendsto_nhds_unique (hL _) (tendsto_const_nhds.congr fun n => by rw [← h_option_equiv_eq n]; rfl)
  refine ⟨L, fun O' h => h_support_finite_3 O' (.of_forall fun n => hG n O' h), h_val_bound_11, fun p q r hr => ?_⟩
  have opaque_X_property_from_group_data : L.d (.inl p) (.inl q) = F.d p q := by rw [← L.pullback_distance_simp Sum.inl p q, h_val_bound_11]
  have t := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add r).mul_const
    (F.d p q)).mono_left Nat.hyperfilter_le_atTop
  rw [add_zero] at t
  have h1 := le_of_tendsto_of_tendsto' (distance_continuity_under_limit hL _ _) t fun n => by
    simpa using (h_choose_10 n p q r hr).1
  have h2 := le_of_tendsto_of_tendsto' (distance_continuity_under_limit hL _ _) tendsto_const_nhds
    fun n => (h_choose_10 n p q r hr).2
  have h3 := L.distance_triangle_inequality_entropy_valuation_growth (.inl p) (.inr (p, q, r)) (.inl q)
  rw [opaque_X_property_from_group_data] at h3
  constructor <;> linarith

private inductive binary_tree (P : Type) : Type
  | of (p : P)
  | to_transfer_data (a b : binary_tree P) (r : ℝ)

private def binary_tree.depth : binary_tree P → ℕ
  | .of _ => 0
  | .to_transfer_data a b _ => max a.depth b.depth + 1

private def binary_tree.orbit_set_def : binary_tree P → P
  | .of p => p
  | .to_transfer_data a _ _ => a.orbit_set_def

private def binary_tree.quantize_step (n : ℕ) : binary_tree P → binary_tree P ⊕ binary_tree P × binary_tree P × ℝ
  | .of p => .inl (.of p)
  | .to_transfer_data a b r => if max a.depth b.depth + 1 ≤ n then .inl (.to_transfer_data a b r) else .inr (a, b, r)

private theorem binary_tree.depth_le_n_injection_is_inl {n : ℕ} {t : binary_tree P} (h : t.depth ≤ n) :
    t.quantize_step n = .inl t := by
  cases t with
  | of p => rfl
  | to_transfer_data a b r => simp only [binary_tree.quantize_step]; exact if_pos h

private def approx_agreement_structure (n : ℕ) (H K : valuation_class_entropy_decomposition_determinant_3 (binary_tree P)) : Prop :=
  ∀ x : valuation_data_entropy_decomposition_determinant_3 (binary_tree P), (∀ v, (x.y v).depth ≤ n) → H.val x = K.val x

private theorem approx_agreement_structure.decomposition_of_d {n : ℕ} {H K : valuation_class_entropy_decomposition_determinant_3 (binary_tree P)} (h : approx_agreement_structure n H K) {a b : binary_tree P}
    (ha : a.depth ≤ n) (hb : b.depth ≤ n) : H.d a b = K.d a b := by
  simp only [d, g]
  congr 1
  exact h _ fun v => by fin_cases v <;> simp [ha, hb]

private theorem exists_depth_n_exact_extension {O : Option growth_class_entropy_decomposition_determinant_3} (n : ℕ)
    (H : {H : valuation_class_entropy_decomposition_determinant_3 (binary_tree P) // H.filter_satisfies_on_option O}) :
    ∃ K : {H : valuation_class_entropy_decomposition_determinant_3 (binary_tree P) // H.filter_satisfies_on_option O}, approx_agreement_structure n K.1 H.1 ∧
      ∀ a b : binary_tree P, max a.depth b.depth = n → ∀ r ∈ Set.Icc (0 : ℝ) 1,
        K.1.d a (.to_transfer_data a b r) = r * H.1.d a b ∧ K.1.d (.to_transfer_data a b r) b = (1 - r) * H.1.d a b := by
  obtain ⟨G, hG, hGH, eval_homogeneous_division_equivalence⟩ := H.1.exists_exact_extension O H.2
  refine ⟨⟨G.preimage_2 (binary_tree.quantize_step n), hG.preimage_2 _⟩, fun x hx => ?_, fun a b hab r hr => ?_⟩
  · have e : binary_tree.quantize_step n ∘ x.y = Sum.inl ∘ x.y := funext fun v => binary_tree.depth_le_n_injection_is_inl (hx v)
    show G.val _ = _
    rw [e, ← hGH]
    rfl
  have hg : binary_tree.quantize_step n (.to_transfer_data a b r) = .inr (a, b, r) := by
    simp only [binary_tree.quantize_step]; exact if_neg (by omega)
  simp only [pullback_distance_simp, binary_tree.depth_le_n_injection_is_inl (show a.depth ≤ n by omega),
    binary_tree.depth_le_n_injection_is_inl (show b.depth ≤ n by omega), hg]
  exact eval_homogeneous_division_equivalence a b r hr

theorem exists_embedding_into_metric_space (O : Option growth_class_entropy_decomposition_determinant_3) (hF : F.filter_satisfies_on_option O) :
    ∃ (Q : Type) (G : convex_space Q) (i : P → Q), G.tovaluation_class_entropy_decomposition_determinant_3.preimage_2 i = F ∧ G.tovaluation_class_entropy_decomposition_determinant_3.filter_satisfies_on_option O := by
  choose R hRA h_has_fderiv_3 using
    fun n (H : {H : valuation_class_entropy_decomposition_determinant_3 (binary_tree P) // H.filter_satisfies_on_option O}) => exists_depth_n_exact_extension n H
  let S : ℕ → {H : valuation_class_entropy_decomposition_determinant_3 (binary_tree P) // H.filter_satisfies_on_option O} := fun n =>
    Nat.rec ⟨F.preimage_2 binary_tree.orbit_set_def, hF.preimage_2 _⟩ R n
  have u_range_countable : ∀ n m, n ≤ m → approx_agreement_structure n (S m).1 (S n).1 := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hnm ih =>
      exact fun x hx => (hRA m (S m) x fun v => (hx v).trans hnm).trans (ih x hx)
  have hD : ∀ (x : valuation_data_entropy_decomposition_determinant_3 (binary_tree P)) v, (x.y v).depth ≤ univ.sup fun v => (x.y v).depth :=
    fun x v => le_sup (f := fun v => (x.y v).depth) (mem_univ v)
  have lim : ∀ x : valuation_data_entropy_decomposition_determinant_3 (binary_tree P), Tendsto (fun m => (S m).1.val x) atTop
      (𝓝 ((S (univ.sup fun v => (x.y v).depth)).1.val x)) := fun x =>
    tendsto_const_nhds.congr' <| (eventually_ge_atTop _).mono fun m hm =>
      (u_range_countable _ m hm x (hD x)).symm
  obtain ⟨L, h_fderiv_dot, h_support_finite_3⟩ := limit_preserves_openness (fun m => (S m).1) _ lim
  have agree : ∀ k, approx_agreement_structure k L (S k).1 := fun k x hx => by
    rw [h_fderiv_dot]
    exact (u_range_countable _ _ (le_max_left _ k) x (hD x)).symm.trans (u_range_countable k _ (le_max_right _ k) x hx)
  refine ⟨binary_tree P, ⟨L, binary_tree.to_transfer_data, fun p q r hr => ?_⟩, binary_tree.of, ?_,
    fun O' h => h_support_finite_3 O' (.of_forall fun m => (S m).2 O' h)⟩
  · have h := le_max_left p.depth q.depth
    have h' := le_max_right p.depth q.depth
    rw [(agree _).decomposition_of_d (h.trans (Nat.le_succ _)) (le_refl (binary_tree.to_transfer_data p q r).depth),
      (agree _).decomposition_of_d (le_refl (binary_tree.to_transfer_data p q r).depth) (h'.trans (Nat.le_succ _)),
      (agree _).decomposition_of_d h h']
    exact h_has_fderiv_3 _ (S _) p q rfl r hr
  · ext x
    show L.val _ = _
    rw [agree 0 _ fun _ => le_rfl]
    rfl

theorem relation_image_theta_series_lie_algebra : ∃ (Q : Type) (G : convex_space Q) (i : P → Q), G.tovaluation_class_entropy_decomposition_determinant_3.preimage_2 i = F := by
  obtain ⟨Q, G, i, h, -⟩ := F.exists_embedding_into_metric_space none (by simp [filter_satisfies_on_option])
  exact ⟨Q, G, i, h⟩

theorem exists_embedding_with_property_entropy_valuation_growth {O : growth_class_entropy_decomposition_determinant_3} (hF : F.cell_lifting_data O) :
    ∃ (Q : Type) (G : convex_space Q) (i : P → Q), G.tovaluation_class_entropy_decomposition_determinant_3.preimage_2 i = F ∧ G.cell_lifting_data O := by
  obtain ⟨Q, G, i, h, hG⟩ := F.exists_embedding_into_metric_space (some O) fun _ h => by cases h; exact hF
  exact ⟨Q, G, i, h, hG O rfl⟩

end valuation_class_entropy_decomposition_determinant_3

end entropy_decomposition_determinant
