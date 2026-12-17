module

public import Proofs.convex_combination_bound
public import Proofs.convex_approximation_bounds

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace valuation_class_entropy_decomposition_determinant_2
variable {P : Type} (F : valuation_class_entropy_decomposition_determinant_2 P)

def filter_satisfies_on_option (O : Option growth_class_entropy_decomposition_determinant_2) (F : valuation_class_entropy_decomposition_determinant_2 P) : Prop := ∀ O' ∈ O, F.cell_lifting_data O'

private theorem filter_satisfies_on_option.reindex_T {Q : Type} {O : Option growth_class_entropy_decomposition_determinant_2} {F : valuation_class_entropy_decomposition_determinant_2 P} (hF : F.filter_satisfies_on_option O) (f : Q → P) :
    (F.reindex_T f).filter_satisfies_on_option O := fun O' h => cell_lifting_data.reindex_T (hF O' h) f

private theorem exists_sum_type_filter_extension {Z Ω : Type} [Fintype Ω] {O : Option growth_class_entropy_decomposition_determinant_2} (hF : F.filter_satisfies_on_option O) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : valuation_class_entropy_decomposition_determinant_2 (P ⊕ Z), G.filter_satisfies_on_option O ∧ G.reindex_T Sum.inl = F ∧
      ∀ a b, G.d a b ≤ ∑ ω, w ω * F.d (Sum.elim id (σ ω) a) (Sum.elim id (σ ω) b) := by
  have ext : ∃ G : valuation_class_entropy_decomposition_determinant_2 (P ⊕ Z), G.filter_satisfies_on_option O ∧ G.reindex_T Sum.inl = F ∧
      ∀ x : valuation_data_entropy_decomposition_determinant_3 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.reindex_T (Sum.elim id (σ ω))).val x := by
    cases O with
    | none => exact (F.convex_combination_bound_entropy_valuation_growth w hw hw1 σ).imp fun _ h => ⟨by simp [filter_satisfies_on_option], h⟩
    | some O =>
      exact (F.convex_combination_bound_exists_fintype O (hF O rfl) w hw hw1 σ).imp fun _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, h.2⟩
  obtain ⟨G, hG, germ_weighted_count, hle⟩ := ext
  refine ⟨G, hG, germ_weighted_count, fun a b => ?_⟩
  refine (div_le_div_of_nonneg_right (hle (mk_valuation_data_entropy_decomposition_determinant (constant_on_finset_indicator (A := Bool) univ) ![a, b]))
    (Real.log_nonneg one_le_two)).trans_eq ?_
  rw [sum_div]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_div_assoc, ← F.map_d_valuation]
  rfl

private noncomputable def threshold_select_pair (N : ℕ) (ω : Fin N) (z : P × P × ℝ) : P :=
  if ω.val < ⌈z.2.2 * N⌉₊ then z.2.1 else z.1

private theorem weight_nnratio {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s : ℝ, r ≤ s ∧ s ≤ r + 1 / N ∧ ∀ a b : ℝ,
      ∑ ω : Fin N, (1 / N : ℝ) * (if ω.val < ⌈r * N⌉₊ then a else b) = s * a + (1 - s) * b := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : ⌈r * N⌉₊ ≤ N := Nat.ceil_le.2 (mul_le_of_le_one_left hN'.le hr.2)
  refine ⟨⌈r * N⌉₊ / N, (le_div_iff₀ hN').2 (Nat.le_ceil _), ?_, fun a b => ?_⟩
  · rw [div_le_iff₀ hN', add_mul, one_div_mul_cancel hN'.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg hr.1 hN'.le)).le
  · have hsplit : ∀ ω : Fin N, (if ω.val < ⌈r * N⌉₊ then a else b) =
        b + if ω.val < ⌈r * N⌉₊ then a - b else 0 := fun ω => by split_ifs <;> ring
    simp only [hsplit]
    rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, sum_const, Fin.card_filter_val_lt, min_eq_right hk,
      card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    field_simp
    ring

private def lift_to_extended_index : P ⊕ P × P × ℝ → P := Sum.elim id Prod.fst

private noncomputable def aux_diameter_fn : P ⊕ P × P × ℝ → ℝ := Sum.elim 0 fun z => F.d z.1 z.2.1

private theorem d_bound_by_aux_fn (N : ℕ) (ω : Fin N) (a : P ⊕ P × P × ℝ) :
    F.d (lift_to_extended_index a) (Sum.elim id (threshold_select_pair N ω) a) ≤ F.aux_diameter_fn a := by
  rcases a with p | ⟨p, q, r⟩
  · simp [lift_to_extended_index, aux_diameter_fn, F.d_self_eq_zero]
  · simp only [lift_to_extended_index, aux_diameter_fn, threshold_select_pair, Sum.elim_inr]
    split_ifs
    exacts [le_rfl, (F.d_self_eq_zero p).trans_le (F.frame_degree_nonneg p q)]

private theorem approximate_metric_extension {O : Option growth_class_entropy_decomposition_determinant_2} (hF : F.filter_satisfies_on_option O) {N : ℕ} (hN : 0 < N) :
    ∃ G : valuation_class_entropy_decomposition_determinant_2 (P ⊕ P × P × ℝ), G.filter_satisfies_on_option O ∧ G.reindex_T Sum.inl = F ∧
      (∀ a b, G.d a b ≤ F.aux_diameter_fn a + F.d (lift_to_extended_index a) (lift_to_extended_index b) + F.aux_diameter_fn b) ∧ ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        G.d (.inl p) (.inr (p, q, r)) ≤ (r + 1 / N) * F.d p q ∧ G.d (.inr (p, q, r)) (.inl q) ≤ (1 - r) * F.d p q := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hw1 : ∑ _ω : Fin N, (1 / N : ℝ) = 1 := by simp [hN'.ne']
  obtain ⟨G, hG, germ_weighted_count, hle⟩ := F.exists_sum_type_filter_extension hF (fun _ : Fin N => 1 / N) (fun _ => by positivity) hw1 (threshold_select_pair N)
  refine ⟨G, hG, germ_weighted_count, fun a b => ?_, fun p q r hr => ?_⟩
  · refine ((hle a b).trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (by positivity))).trans_eq
      (by rw [← sum_mul, hw1, one_mul])
    have ha := F.d_bound_by_aux_fn N ω a
    have hb := F.d_bound_by_aux_fn N ω b
    have t₁ := F.d_triangle_ineq (Sum.elim id (threshold_select_pair N ω) a) (lift_to_extended_index a) (Sum.elim id (threshold_select_pair N ω) b)
    have t₂ := F.d_triangle_ineq (lift_to_extended_index a) (lift_to_extended_index b) (Sum.elim id (threshold_select_pair N ω) b)
    rw [F.d_symm] at ha
    linarith
  · obtain ⟨s, hs₁, hs₂, hs⟩ := weight_nnratio hN hr
    have h₁ := hle (.inl p) (.inr (p, q, r))
    have h₂ := hle (.inr (p, q, r)) (.inl q)
    simp only [Sum.elim_inl, Sum.elim_inr, id, threshold_select_pair, apply_ite (F.d p), apply_ite (F.d · q), F.d_self_eq_zero, hs] at h₁ h₂
    have hd := F.frame_degree_nonneg p q
    constructor <;> nlinarith

theorem exact_metric_extension (O : Option growth_class_entropy_decomposition_determinant_2) (hF : F.filter_satisfies_on_option O) :
    ∃ G : valuation_class_entropy_decomposition_determinant_2 (P ⊕ P × P × ℝ), G.filter_satisfies_on_option O ∧ G.reindex_T Sum.inl = F ∧ ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      G.d (.inl p) (.inr (p, q, r)) = r * F.d p q ∧ G.d (.inr (p, q, r)) (.inl q) = (1 - r) * F.d p q := by
  choose G hG germ_weighted_count homogeneous_poly_eval_bound_galois_valuation_analytic_structure gauss_valuation_on_polynomials using fun n : ℕ => F.approximate_metric_extension hF n.succ_pos
  obtain ⟨H, hH, infimum_related_value⟩ := ultrafilter_limit_exists_rmk_norm_duality (hyperfilter ℕ) G fun a b => ⟨_, .of_forall fun n => homogeneous_poly_eval_bound_galois_valuation_analytic_structure n a b⟩
  have h_reindex_inl : H.reindex_T Sum.inl = F := by
    ext x
    refine tendsto_nhds_unique (hH { x with y := Sum.inl ∘ x.y }) (tendsto_const_nhds.congr fun n => ?_)
    rw [← germ_weighted_count n]
    rfl
  refine ⟨H, fun O' h => infimum_related_value O' (.of_forall fun n => hG n O' h), h_reindex_inl, fun p q r hr => ?_⟩
  have h_sum_bound_4 : Tendsto (fun n : ℕ => (r + 1 / (n.succ : ℝ)) * F.d p q) (hyperfilter ℕ) (𝓝 ((r + 0) * F.d p q)) := by
    refine ((tendsto_const_nhds.add ?_).mul_const _).mono_left Nat.hyperfilter_le_atTop
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h₁ := le_of_tendsto_of_tendsto' (val_convergence_implies_d_convergence hH _ _) h_sum_bound_4 fun n => (gauss_valuation_on_polynomials n p q r hr).1
  have h₂ := le_of_tendsto' (val_convergence_implies_d_convergence hH _ _) fun n => (gauss_valuation_on_polynomials n p q r hr).2
  have triangular_map := H.d_triangle_ineq (.inl p) (.inr (p, q, r)) (.inl q)
  rw [← H.map_d_valuation, h_reindex_inl] at triangular_map
  constructor <;> linarith

private inductive binary_tree (P : Type) : Type
  | of (p : P)
  | linear_combination_nonnegativity (a b : binary_tree P) (r : ℝ)

private def binary_tree.depth : binary_tree P → ℕ
  | .of _ => 0
  | .linear_combination_nonnegativity a b _ => max a.depth b.depth + 1

private def binary_tree.teichmuller_pair_column : binary_tree P → P
  | .of p => p
  | .linear_combination_nonnegativity a _ _ => a.teichmuller_pair_column

private def binary_tree.is_unit_modulation (n : ℕ) : binary_tree P → binary_tree P ⊕ binary_tree P × binary_tree P × ℝ
  | .of p => .inl (.of p)
  | .linear_combination_nonnegativity a b r => if max a.depth b.depth + 1 ≤ n then .inl (.linear_combination_nonnegativity a b r) else .inr (a, b, r)

private theorem binary_tree.binary_tree_unfold_inl_of_shallow {n : ℕ} {t : binary_tree P} (h : t.depth ≤ n) : t.is_unit_modulation n = .inl t := by
  cases t with
  | of p => rfl
  | linear_combination_nonnegativity a b r => exact ite_eq_left h

private def approx_agreement_structure (n : ℕ) (H K : valuation_class_entropy_decomposition_determinant_2 (binary_tree P)) : Prop :=
  ∀ x : valuation_data_entropy_decomposition_determinant_3 (binary_tree P), (∀ v, (x.y v).depth ≤ n) → H.val x = K.val x

private theorem approx_agreement_structure.agree_up_to_depth_implies_d_equal {n : ℕ} {H K : valuation_class_entropy_decomposition_determinant_2 (binary_tree P)} (h : approx_agreement_structure n H K) {a b : binary_tree P} (ha : a.depth ≤ n)
    (hb : b.depth ≤ n) : H.d a b = K.d a b :=
  congrArg (· / Real.log 2) (h (mk_valuation_data_entropy_decomposition_determinant _ ![a, b]) fun v => by fin_cases v <;> assumption)

private theorem extend_metric_to_depth_n {O : Option growth_class_entropy_decomposition_determinant_2} (n : ℕ) (H : {H : valuation_class_entropy_decomposition_determinant_2 (binary_tree P) // H.filter_satisfies_on_option O}) :
    ∃ K : {H : valuation_class_entropy_decomposition_determinant_2 (binary_tree P) // H.filter_satisfies_on_option O}, approx_agreement_structure n K.1 H.1 ∧
      ∀ a b : binary_tree P, max a.depth b.depth = n → ∀ r ∈ Set.Icc (0 : ℝ) 1,
        K.1.d a (.linear_combination_nonnegativity a b r) = r * H.1.d a b ∧ K.1.d (.linear_combination_nonnegativity a b r) b = (1 - r) * H.1.d a b := by
  obtain ⟨G, hG, germ_weighted_count, gauss_valuation_on_polynomials⟩ := H.1.exact_metric_extension O H.2
  refine ⟨⟨G.reindex_T (binary_tree.is_unit_modulation n), hG.reindex_T _⟩, fun x hx => ?_, fun a b hn r hr => ?_⟩
  · have hy : binary_tree.is_unit_modulation n ∘ x.y = Sum.inl ∘ x.y := funext fun v => binary_tree.binary_tree_unfold_inl_of_shallow (hx v)
    rw [← germ_weighted_count]
    exact congrArg (fun y => G.val { x with y := y }) hy
  · have hnew : (binary_tree.linear_combination_nonnegativity a b r).is_unit_modulation n = .inr (a, b, r) := ite_eq_right (by omega)
    simp only [map_d_valuation, hnew, binary_tree.binary_tree_unfold_inl_of_shallow (show a.depth ≤ n by omega),
      binary_tree.binary_tree_unfold_inl_of_shallow (show b.depth ≤ n by omega)]
    exact gauss_valuation_on_polynomials a b r hr

theorem metric_extension_with_target (O : Option growth_class_entropy_decomposition_determinant_2) (hF : F.filter_satisfies_on_option O) :
    ∃ (Q : Type) (G : convex_space Q) (i : P → Q), G.tovaluation_class_entropy_decomposition_determinant_2.reindex_T i = F ∧ G.tovaluation_class_entropy_decomposition_determinant_2.filter_satisfies_on_option O := by
  choose next h_log_height_bound_14 gauss_valuation_on_polynomials using extend_metric_to_depth_n (P := P) (O := O)
  let S : ℕ → {H : valuation_class_entropy_decomposition_determinant_2 (binary_tree P) // H.filter_satisfies_on_option O} := Nat.rec ⟨F.reindex_T binary_tree.teichmuller_pair_column, hF.reindex_T _⟩ next
  have upper_range_set_is_closed : ∀ n m, n ≤ m → approx_agreement_structure n (S m).1 (S n).1 := fun n m h x hx => by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact (h_log_height_bound_14 m (S m) x fun v => (hx v).trans h).trans ih
  obtain ⟨G, complex_sign_to_zmod2, infimum_related_value⟩ := limit_exists_with_property (l := atTop) (fun n => (S n).1)
    (fun x => (S (univ.sup fun v => (x.y v).depth)).1.val x) fun x => tendsto_const_nhds.congr' <|
      (eventually_ge_atTop _).mono fun m hm =>
        (upper_range_set_is_closed _ m hm x fun v => le_sup (f := fun v => (x.y v).depth) (mem_univ v)).symm
  have hG : ∀ n, approx_agreement_structure n G (S n).1 := fun n x hx => by
    rw [complex_sign_to_zmod2]
    exact (upper_range_set_is_closed _ n (Finset.sup_le fun v _ => hx v) x fun v =>
      le_sup (f := fun v => (x.y v).depth) (mem_univ v)).symm
  refine ⟨binary_tree P, ⟨G, binary_tree.linear_combination_nonnegativity, fun a b r hr => ?_⟩, binary_tree.of, ?_,
    fun O' h => infimum_related_value O' (.of_forall fun n => (S n).2 O' h)⟩
  · have ha := le_max_left a.depth b.depth
    have hb := le_max_right a.depth b.depth
    rw [(hG _).agree_up_to_depth_implies_d_equal ha hb, (hG _).agree_up_to_depth_implies_d_equal (b := .linear_combination_nonnegativity a b r) (Nat.le_succ_of_le ha) le_rfl,
      (hG _).agree_up_to_depth_implies_d_equal (a := .linear_combination_nonnegativity a b r) le_rfl (Nat.le_succ_of_le hb)]
    exact gauss_valuation_on_polynomials _ (S _) a b rfl r hr
  · ext x
    exact hG 0 { x with y := binary_tree.of ∘ x.y } fun _ => le_rfl

theorem metric_extension_exists : ∃ (Q : Type) (G : convex_space Q) (i : P → Q), G.tovaluation_class_entropy_decomposition_determinant_2.reindex_T i = F :=
  let ⟨Q, G, i, h, _⟩ := F.metric_extension_with_target none (by simp [filter_satisfies_on_option]); ⟨Q, G, i, h⟩

theorem metric_extension_with_property {O : growth_class_entropy_decomposition_determinant_2} (hF : F.cell_lifting_data O) :
    ∃ (Q : Type) (G : convex_space Q) (i : P → Q), G.tovaluation_class_entropy_decomposition_determinant_2.reindex_T i = F ∧ G.cell_lifting_data O :=
  let ⟨Q, G, i, h, h'⟩ := F.metric_extension_with_target (some O) (fun _ h => Option.some.inj h ▸ hF); ⟨Q, G, i, h, h' O rfl⟩

end valuation_class_entropy_decomposition_determinant_2

end entropy_decomposition_determinant
