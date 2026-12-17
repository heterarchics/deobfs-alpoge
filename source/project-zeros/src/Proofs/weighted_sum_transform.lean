module

public import Proofs.node_poly_submodule_lift
public import Proofs.node_polynomial_taylor
public import Proofs.taylor_coeff_minpoly_node
public import Proofs.convolution_submodule_criterion
public import Proofs.submodule_equiv_reindex
public import Proofs.submodule_reindex_membership
public import Proofs.submodule_coloring_predicate

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space

namespace pullback_submodule_and_distance_bounds

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (node : Fin k → ℤ)

def construct_step_submodule (z : Fin k → A.M.F) (b : ℕ) : A.M.Sub (Fin (2 * (2 * b)) × Fin k) :=
  sub_module_lift fun v (m : Fin (2 * (2 * b))) =>
    if (m : ℕ) < b then ⊥ else if (m : ℕ) < 3 * b then (z v).step (2 * (b : ℝ) - m) else ⊤

namespace weighted_sum_and_step_submodule

open taylor_coeff_minpoly_node

def sum_equiv_fin_product {N : ℕ} (c s : ℕ) (h : c + s = N) : (Fin c × Fin k) ⊕ (Fin s × Fin k) ≃ Fin N × Fin k where
  toFun := Sum.elim (fun p => (⟨p.1.val, by have := p.1.isLt; omega⟩, p.2))
    (fun p => (⟨p.1.val + c, by have := p.1.isLt; omega⟩, p.2))
  invFun q := if hq : q.1.val < c then .inl (⟨q.1.val, hq⟩, q.2)
    else .inr (⟨q.1.val - c, by have := q.1.isLt; omega⟩, q.2)
  left_inv := by
    rintro (⟨j, i⟩ | ⟨j, i⟩)
    · simp
    · simp
  right_inv := by
    rintro ⟨⟨j, hj⟩, i⟩
    by_cases hq : j < c
    · simp [hq]
    · simp [hq]
      omega

def zmod_prod_equiv (b : ℕ) :
    ((Fin b × Fin k) ⊕ (Fin (2 * b) × Fin k)) ⊕ (Fin b × Fin k) ≃ Fin (2 * (2 * b)) × Fin k where
  toFun := Sum.elim (Sum.elim (fun p => (⟨p.1.val, by have := p.1.isLt; omega⟩, p.2))
      (fun p => (⟨p.1.val + b, by have := p.1.isLt; omega⟩, p.2)))
    (fun p => (⟨p.1.val + 3 * b, by have := p.1.isLt; omega⟩, p.2))
  invFun q := if hq : q.1.val < b then .inl (.inl (⟨q.1.val, hq⟩, q.2))
    else if hq' : q.1.val < 3 * b then .inl (.inr (⟨q.1.val - b, by omega⟩, q.2))
    else .inr (⟨q.1.val - 3 * b, by have := q.1.isLt; omega⟩, q.2)
  left_inv := by
    rintro ((⟨j, i⟩ | ⟨j, i⟩) | ⟨j, i⟩)
    · simp
    · have := j.isLt
      simp [show ¬ (j.val + b < b) by omega, show j.val + b < 3 * b by omega]
    · have := j.isLt
      simp [show ¬ (j.val + 3 * b < b) by omega, show ¬ (j.val + 3 * b < 3 * b) by omega]
  right_inv := by
    rintro ⟨⟨j, hj⟩, i⟩
    by_cases hq : j < b
    · simp [hq]
    · by_cases hq' : j < 3 * b
      · simp [hq, hq']
        omega
      · simp [hq, hq']
        omega

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

def weighted_sum_transform {N : ℕ} (x : Fin N × Fin k → W) (n : ℕ) (v : Fin k) : W :=
  ∑ p, (taylor_coeff_xi_pow_j node n v p.1 p.2 : ℚ) • x p

theorem weighted_sum_zero_map {N : ℕ} (n : ℕ) (v : Fin k) : weighted_sum_transform node (0 : Fin N × Fin k → W) n v = 0 := by
  simp [weighted_sum_transform]

theorem weighted_sum_equals_matrix_transform (b : ℕ) (x : Fin (2 * b) × Fin k → W) (m : Fin (2 * b)) (v : Fin k) :
    base_tag_true W (matrix_map_int_to_ring ℚ (taylor_coefficient_matrix node b)) x (m, v) = weighted_sum_transform node x m v := by
  rw [mulVec_apply_x]
  rfl

theorem node_split_sum_decomposition {N c s : ℕ} (h : c + s = N) (x : Fin N × Fin k → W) (n : ℕ) (v : Fin k) :
    weighted_sum_transform node x n v = weighted_sum_transform node (x ∘ sum_equiv_fin_product c s h ∘ Sum.inl) n v +
      ∑ p : Fin s × Fin k, (taylor_coeff_xi_pow_j node n v (p.1 + c) p.2 : ℚ) • x (sum_equiv_fin_product c s h (.inr p)) := by
  unfold weighted_sum_transform
  rw [← (sum_equiv_fin_product (k := k) c s h).sum_comp, Fintype.sum_sum_type]
  rfl

theorem node_triple_split_decomposition (b : ℕ) (x : Fin (2 * (2 * b)) × Fin k → W) (n : ℕ) (v : Fin k) :
    weighted_sum_transform node x n v = weighted_sum_transform node (x ∘ zmod_prod_equiv b ∘ Sum.inl ∘ Sum.inl) n v +
      ∑ p : Fin (2 * b) × Fin k, (taylor_coeff_xi_pow_j node n v (p.1 + b) p.2 : ℚ) • x (zmod_prod_equiv b (.inl (.inr p))) +
      ∑ p : Fin b × Fin k, (taylor_coeff_xi_pow_j node n v (p.1 + 3 * b) p.2 : ℚ) • x (zmod_prod_equiv b (.inr p)) := by
  unfold weighted_sum_transform
  rw [← (zmod_prod_equiv (k := k) b).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

theorem shifted_weight_sum_identity {N : ℕ} (y : Fin N × Fin k → W) (n s : ℕ) (v : Fin k) :
    ∑ p : Fin N × Fin k, (taylor_coeff_xi_pow_j node n v (p.1 + s) p.2 : ℚ) • y p =
      ∑ q ∈ Finset.range (n + 1), (chain_module_at_index node s q v : ℚ) • weighted_sum_transform node y (n - q) v := by
  simp_rw [taylor_coeff_convolution_upper node v n _ _ s, Int.cast_sum, Int.cast_mul, Finset.sum_smul, mul_smul]
  unfold weighted_sum_transform
  simp_rw [Finset.smul_sum]
  exact Finset.sum_comm

theorem shifted_weight_sum_shifted_index {N : ℕ} (y : Fin N × Fin k → W) (n s : ℕ) (v : Fin k) :
    ∑ p : Fin N × Fin k, (taylor_coeff_xi_pow_j node (n + s) v (p.1 + s) p.2 : ℚ) • y p =
      ∑ q ∈ Finset.range (n + 1), (chain_module_at_index node s (s + q) v : ℚ) • weighted_sum_transform node y (n - q) v := by
  simp_rw [taylor_coeff_convolution_lower node v n _ _ s, Int.cast_sum, Int.cast_mul, Finset.sum_smul, mul_smul]
  unfold weighted_sum_transform
  simp_rw [Finset.smul_sum]
  exact Finset.sum_comm

theorem vanishing_implies_zero_by_injectivity (hinj : Function.Injective node) (b c s : ℕ) (h : c + s = 2 * b)
    (y : Fin s × Fin k → A.M.W) (hy : ∀ n < s, ∀ v, weighted_sum_transform node y n v = 0) : y = 0 := by
  let x : Fin (2 * b) × Fin k → A.M.W := Sum.elim 0 y ∘ (sum_equiv_fin_product c s h).symm
  have hx : base_tag_true A.M.W (matrix_map_int_to_ring ℚ (taylor_coefficient_matrix node b)) x = base_tag_true A.M.W (matrix_map_int_to_ring ℚ (taylor_coefficient_matrix node b)) 0 := by
    rw [map_zero]
    funext mv
    rw [weighted_sum_equals_matrix_transform, node_split_sum_decomposition node h, Pi.zero_apply]
    have hl : x ∘ sum_equiv_fin_product c s h ∘ Sum.inl = 0 := by
      funext p
      simp [x]
    have hr : ∀ p, x (sum_equiv_fin_product c s h (.inr p)) = y p := fun p => by simp [x]
    simp only [hl, hr, weighted_sum_zero_map, zero_add]
    rw [shifted_weight_sum_identity]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq' := Finset.mem_range.mp hq
    by_cases hqc : q < c
    · rw [taylor_coeff_minpoly_low_degree_vanishes node _ hqc, Int.cast_zero, zero_smul]
    · have := mv.1.isLt
      rw [hy _ (by omega), _root_.smul_zero]
  have h0 : x = 0 := submodule_equiv_and_matrix.injective_int_to_rat_matrix (first_matrix_mulvec_injective node hinj b) hx
  funext p
  have := congrFun h0 (sum_equiv_fin_product c s h (.inr p))
  simpa [x] using this

def step_submodule_selector (z : A.M.F) (b m : ℕ) : A.M.Sub Unit :=
  if m < b then ⊥ else if m < 3 * b then z.step (2 * (b : ℝ) - m) else ⊤

theorem selector_bottom_below_b (z : A.M.F) {b m : ℕ} (h : m < b) : step_submodule_selector z b m = ⊥ := by
  simp [step_submodule_selector, h]

theorem selector_step_mid_range (z : A.M.F) {b n : ℕ} (h : n < 2 * b) : step_submodule_selector z b (n + b) = z.step ((b : ℝ) - n) := by
  rw [step_submodule_selector, if_neg (by omega), if_pos (by omega)]
  congr 1
  push_cast
  ring

theorem selector_top_above_3b (z : A.M.F) {b m : ℕ} (h : 3 * b ≤ m) : step_submodule_selector z b m = ⊤ := by
  rw [step_submodule_selector, if_neg (by omega), if_neg (by omega)]

theorem selector_satisfies_property (z : A.M.F) (hz : A.finite_step_range_condition z) (b m : ℕ) : A.sub_module_closure_inductive (step_submodule_selector z b m) := by
  unfold step_submodule_selector
  split_ifs
  · exact bottom_submodule_is_good
  · exact hz.2 _
  · exact top_submodule_is_good

theorem pull_membership_iff_pointwise (b : ℕ) (U : Fin k → Fin (2 * b) → A.M.Sub Unit)
    (x : Fin (2 * b) × Fin k → A.M.W) :
    x ∈ (pull node b (sub_module_lift U)).1 ↔
      ∀ v (m : Fin (2 * b)), (fun _ : Unit => weighted_sum_transform node x m v) ∈ (U v m).1 := by
  unfold pull sub_module_lift
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup, submodule_reindex_membership.pi_mem_iff_forall, weighted_sum_equals_matrix_transform]

def step_comap_submodule (z : A.M.F) (b n : ℕ) : Submodule ℚ A.M.W :=
  (z.step ((b : ℝ) - n)).1.comap (LinearMap.pi fun _ : Unit => LinearMap.id)

theorem step_comap_membership_iff (z : A.M.F) (b n : ℕ) (y : A.M.W) :
    y ∈ step_comap_submodule z b n ↔ (fun _ : Unit => y) ∈ (z.step ((b : ℝ) - n)).1 := Iff.rfl

theorem step_comap_monotone (z : A.M.F) (b : ℕ) : Monotone (step_comap_submodule z b) := fun n n' h =>
  Submodule.comap_mono (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.mp (z.anti (by
    have : (n : ℝ) ≤ n' := by exact_mod_cast h
    linarith)))

theorem pull_step_comap_membership_iff (b : ℕ) (z : Fin k → A.M.F) (y : Fin (2 * b) × Fin k → A.M.W) :
    y ∈ (pull node b (step_sub_module z b)).1 ↔ ∀ v, ∀ n < 2 * b, weighted_sum_transform node y n v ∈ step_comap_submodule (z v) b n := by
  rw [show step_sub_module z b = sub_module_lift fun v (m : Fin (2 * b)) => (z v).step ((b : ℝ) - m) from rfl,
    pull_membership_iff_pointwise]
  simp only [step_comap_membership_iff]
  exact forall_congr' fun v => Fin.forall_iff

theorem pull_selector_membership_iff (b : ℕ) (z : Fin k → A.M.F) (x : Fin (2 * (2 * b)) × Fin k → A.M.W) :
    x ∈ (pull node (2 * b) (construct_step_submodule z b)).1 ↔
      ∀ v, ∀ m < 2 * (2 * b), (fun _ : Unit => weighted_sum_transform node x m v) ∈ (step_submodule_selector (z v) b m).1 := by
  rw [construct_step_submodule, pull_membership_iff_pointwise]
  exact forall_congr' fun v => Fin.forall_iff

theorem node_eval_left_left_decomposition (b : ℕ) (x : Fin (2 * (2 * b)) × Fin k → W) {n : ℕ} (hn : n < b) (v : Fin k) :
    weighted_sum_transform node x n v = weighted_sum_transform node (x ∘ zmod_prod_equiv b ∘ Sum.inl ∘ Sum.inl) n v := by
  have hm : ∑ p : Fin (2 * b) × Fin k, (taylor_coeff_xi_pow_j node n v (p.1 + b) p.2 : ℚ) •
      x (zmod_prod_equiv b (.inl (.inr p))) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [taylor_coeff_low_degree_vanishes node v _ (by omega), Int.cast_zero, zero_smul]
  have hh : ∑ p : Fin b × Fin k, (taylor_coeff_xi_pow_j node n v (p.1 + 3 * b) p.2 : ℚ) • x (zmod_prod_equiv b (.inr p)) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [taylor_coeff_low_degree_vanishes node v _ (by omega), Int.cast_zero, zero_smul]
  rw [node_triple_split_decomposition, hm, hh, add_zero, add_zero]

theorem node_eval_shifted_convolution (b : ℕ) (x : Fin (2 * (2 * b)) × Fin k → W)
    (hL : x ∘ zmod_prod_equiv b ∘ Sum.inl ∘ Sum.inl = 0) {n : ℕ} (hn : n < 2 * b) (v : Fin k) :
    weighted_sum_transform node x (n + b) v = ∑ q ∈ Finset.range (n + 1),
      (chain_module_at_index node b (b + q) v : ℚ) • weighted_sum_transform node (x ∘ zmod_prod_equiv b ∘ Sum.inl ∘ Sum.inr) (n - q) v := by
  have hh : ∑ p : Fin b × Fin k, (taylor_coeff_xi_pow_j node (n + b) v (p.1 + 3 * b) p.2 : ℚ) •
      x (zmod_prod_equiv b (.inr p)) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [taylor_coeff_low_degree_vanishes node v _ (by omega), Int.cast_zero, zero_smul]
  rw [node_triple_split_decomposition, hL, weighted_sum_zero_map, hh, zero_add, add_zero]
  exact shifted_weight_sum_shifted_index node (x ∘ zmod_prod_equiv b ∘ Sum.inl ∘ Sum.inr) n b v

theorem pull_decomposition_iff (hinj : Function.Injective node) (b : ℕ) (z : Fin k → A.M.F)
    (x : Fin (2 * (2 * b)) × Fin k → A.M.W) :
    x ∈ (pull node (2 * b) (construct_step_submodule z b)).1 ↔
      x ∘ zmod_prod_equiv b ∘ Sum.inl ∘ Sum.inl = 0 ∧
        x ∘ zmod_prod_equiv b ∘ Sum.inl ∘ Sum.inr ∈ (pull node b (step_sub_module z b)).1 := by
  have hc : ∀ v, ((fun q => (chain_module_at_index node b (b + q) v : ℚ)) 0) ≠ 0 := fun v => by
    simpa using taylor_coeff_minpoly_top_degree_nonzero node hinj v b
  rw [pull_selector_membership_iff, pull_step_comap_membership_iff]
  constructor
  · intro hx
    have ideal_restriction_norm_bound : ∀ n < b, ∀ v, weighted_sum_transform node (x ∘ zmod_prod_equiv b ∘ Sum.inl ∘ Sum.inl) n v = 0 := by
      intro n hn v
      have := hx v n (by omega)
      rw [selector_bottom_below_b _ hn, submodule_reindex_membership.mem_bot_iff_x] at this
      rw [← node_eval_left_left_decomposition node b x hn]
      exact congrFun this ()
    have hL := vanishing_implies_zero_by_injectivity node hinj b b b (by ring) _ ideal_restriction_norm_bound
    refine ⟨hL, fun v => ?_⟩
    refine (convolution_submodule_criterion.convolution_in_submodule_iff (step_comap_submodule (z v) b) (step_comap_monotone (z v) b)
      (fun q => (chain_module_at_index node b (b + q) v : ℚ)) (hc v) _ _).mp ?_
    intro n hn
    have := hx v (n + b) (by omega)
    rw [selector_step_mid_range _ hn, node_eval_shifted_convolution node b x hL hn] at this
    exact this
  · rintro ⟨hL, hM⟩ v m hm
    rcases lt_or_ge m b with h1 | h1
    · rw [selector_bottom_below_b _ h1, submodule_reindex_membership.mem_bot_iff_x, node_eval_left_left_decomposition node b x h1, hL, weighted_sum_zero_map]
      rfl
    · rcases lt_or_ge m (3 * b) with h2 | h2
      · obtain ⟨n, rfl⟩ : ∃ n, m = n + b := ⟨m - b, by omega⟩
        rw [selector_step_mid_range _ (by omega), node_eval_shifted_convolution node b x hL (by omega)]
        exact (convolution_submodule_criterion.convolution_in_submodule_iff (step_comap_submodule (z v) b) (step_comap_monotone (z v) b)
      (fun q => (chain_module_at_index node b (b + q) v : ℚ)) (hc v) _ _).mpr
          (hM v) n (by omega)
      · rw [selector_top_above_3b _ h2]
        exact Submodule.mem_top

theorem pull_double_block_structure (hinj : Function.Injective node) (b : ℕ) (z : Fin k → A.M.F) :
    pull node (2 * b) (construct_step_submodule z b) =
      equiv_index (zmod_prod_equiv b) (add_bounded_sub_properties (add_bounded_sub_properties (⊥ : A.M.Sub (Fin b × Fin k)) (pull node b (step_sub_module z b))) ⊤) := by
  refine (submodule_equiv_and_matrix.equiv_submodule_eq_of_reindex _ fun x => ?_).symm
  rw [pull_decomposition_iff node hinj, submodule_reindex_membership.mem_sup_sum_iff, submodule_reindex_membership.mem_sup_sum_iff, submodule_reindex_membership.mem_bot_iff_x]
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_top_carrier, Submodule.mem_top, and_true]
  rfl

theorem pull_preserves_property_weighted_sum_and_step_submodule (b : ℕ) {z : Fin k → A.M.F} (hz : ∀ v, A.finite_step_range_condition (z v)) :
    A.sub_module_closure_inductive (pull node b (step_sub_module z b)) :=
  good_closed_under_matrix_preimage _ (sub_preserves fun v => fintype_submodule_property fun m => (hz v).2 _)

theorem degree_sum_step_identity (d : entropy_structure A) (b : ℕ) (z : A.M.F) :
    ∑ m : Fin (2 * (2 * b)), d.deg (step_submodule_selector z b m) = ∑ n : Fin (2 * b), d.deg (z.step ((b : ℝ) - n)) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => d.deg (step_submodule_selector z b m)),
    Fin.sum_univ_eq_sum_range (fun n => d.deg (z.step ((b : ℝ) - n))),
    show 2 * (2 * b) = b + (2 * b + b) by ring]
  simp only [Finset.sum_range_add]
  have h1 : ∑ m ∈ Finset.range b, d.deg (step_submodule_selector z b m) = 0 :=
    Finset.sum_eq_zero fun m hm => by rw [selector_bottom_below_b _ (Finset.mem_range.mp hm), d.degree_bot_eq_zero_height_and_prime_bounds_2]
  have h3 : ∑ m ∈ Finset.range b, d.deg (step_submodule_selector z b (b + (2 * b + m))) = 0 :=
    Finset.sum_eq_zero fun m _ => by rw [selector_top_above_3b _ (by omega), d.degree_top_eq_zero_height_and_prime_bounds_2]
  rw [h1, h3, zero_add, add_zero]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [add_comm b n, selector_step_mid_range _ (Finset.mem_range.mp hn)]

end weighted_sum_and_step_submodule

open weighted_sum_and_step_submodule taylor_coeff_minpoly_node

theorem degree_equality_pull_double (d : entropy_structure A) (hinj : Function.Injective node) {b : ℕ} (hb : 1 ≤ b)
    {z : Fin k → A.M.F} (hz : ∀ v, A.finite_step_range_condition (z v)) :
    d.deg (pull node (2 * b) (construct_step_submodule z b)) = d.deg (pull node b (step_sub_module z b)) ∧
      d.deg (construct_step_submodule z b) = d.deg (step_sub_module z b) := by
  constructor
  · have hΓ := pull_preserves_property_weighted_sum_and_step_submodule node b hz
    rw [pull_double_block_structure node hinj, d.reindex _ _ (good_closed_under_sum_type (good_closed_under_sum_type bottom_submodule_is_good hΓ) top_submodule_is_good),
      d.sum_submodule _ _ (good_closed_under_sum_type bottom_submodule_is_good hΓ) top_submodule_is_good, d.sum_submodule _ _ bottom_submodule_is_good hΓ, d.degree_bot_eq_zero_height_and_prime_bounds_2, d.degree_top_eq_zero_height_and_prime_bounds_2,
      zero_add, add_zero]
  · have hV : step_sub_module z b = sub_module_lift fun v (m : Fin (2 * b)) => (z v).step ((b : ℝ) - m) := rfl
    have hD : construct_step_submodule z b = sub_module_lift fun v (m : Fin (2 * (2 * b))) => step_submodule_selector (z v) b m := rfl
    rw [hD, hV, sub_module_lift, sub_module_lift,
      d.degree_subprod_eq_sum fun v => fintype_submodule_property fun (m : Fin (2 * (2 * b))) => selector_satisfies_property (z v) (hz v) b m,
      d.degree_subprod_eq_sum fun v => fintype_submodule_property fun (m : Fin (2 * b)) => (hz v).2 _]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [d.degree_union_sum fun (m : Fin (2 * (2 * b))) => selector_satisfies_property (z v) (hz v) b m,
      d.degree_union_sum fun (m : Fin (2 * b)) => (hz v).2 _]
    exact degree_sum_step_identity d b (z v)

theorem base_case_vanishes (d : entropy_structure A) (hinj : Function.Injective node) :
    degree_drop node d 1 (sub_module_lift fun _ (m : Fin (2 * 1)) => if (m : ℕ) = 0 then ⊥ else ⊤) = 0 := by
  have hw : ∀ m : Fin (2 * 1), A.sub_module_closure_inductive (if (m : ℕ) = 0 then (⊥ : A.M.Sub Unit) else ⊤) := fun m => by
    split_ifs
    · exact bottom_submodule_is_good
    · exact top_submodule_is_good
  have total_coeff_degree : ∀ m : Fin (2 * 1), d.deg (if (m : ℕ) = 0 then (⊥ : A.M.Sub Unit) else ⊤) = 0 := fun m => by
    split_ifs
    · exact d.degree_bot_eq_zero_height_and_prime_bounds_2
    · exact d.degree_top_eq_zero_height_and_prime_bounds_2
  have h1 : d.deg (sub_module_lift fun _ (m : Fin (2 * 1)) => if (m : ℕ) = 0 then (⊥ : A.M.Sub Unit) else ⊤ :
      A.M.Sub (Fin (2 * 1) × Fin k)) = 0 := by
    rw [sub_module_lift, d.degree_subprod_eq_sum fun v => fintype_submodule_property hw]
    exact Finset.sum_eq_zero fun v _ => by
      rw [d.degree_union_sum hw]
      exact Finset.sum_eq_zero fun m _ => total_coeff_degree m
  have hsplit : ∀ x : Fin (2 * 1) × Fin k → A.M.W, ∀ v,
      weighted_sum_transform node x 0 v = weighted_sum_transform node (x ∘ sum_equiv_fin_product 1 1 rfl ∘ Sum.inl) 0 v := fun x v => by
    rw [node_split_sum_decomposition node (c := 1) (s := 1) rfl x 0 v, Finset.sum_eq_zero, add_zero]
    intro p _
    rw [taylor_coeff_low_degree_vanishes node v _ (by omega), Int.cast_zero, zero_smul]
  have pullback_pos_def_instance : pull node 1 (sub_module_lift fun _ (m : Fin (2 * 1)) => if (m : ℕ) = 0 then ⊥ else ⊤) =
      equiv_index (sum_equiv_fin_product 1 1 rfl) (add_bounded_sub_properties (⊥ : A.M.Sub (Fin 1 × Fin k)) ⊤) := by
    refine (submodule_equiv_and_matrix.equiv_submodule_eq_of_reindex _ fun x => ?_).symm
    rw [pull_membership_iff_pointwise, submodule_reindex_membership.mem_sup_sum_iff, submodule_reindex_membership.mem_bot_iff_x]
    simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_top_carrier, Submodule.mem_top, and_true]
    constructor
    · intro hL v m
      by_cases hm : (m : ℕ) = 0
      · rw [if_pos hm, submodule_reindex_membership.mem_bot_iff_x, hm, hsplit]
        change (fun _ : Unit => weighted_sum_transform node ((fun i => x (sum_equiv_fin_product 1 1 rfl i)) ∘ Sum.inl) 0 v) = 0
        rw [hL, weighted_sum_zero_map]
        rfl
      · rw [if_neg hm]
        exact Submodule.mem_top
    · intro hx
      refine vanishing_implies_zero_by_injectivity node hinj 1 1 1 rfl _ fun n hn v => ?_
      obtain rfl : n = 0 := by omega
      have := hx v ⟨0, by norm_num⟩
      rw [if_pos rfl, submodule_reindex_membership.mem_bot_iff_x] at this
      exact (hsplit x v).symm.trans (congrFun this ())
  rw [degree_drop, h1, pullback_pos_def_instance, d.reindex _ _ (good_closed_under_sum_type bottom_submodule_is_good top_submodule_is_good), d.sum_submodule _ _ bottom_submodule_is_good top_submodule_is_good,
    d.degree_bot_eq_zero_height_and_prime_bounds_2, d.degree_top_eq_zero_height_and_prime_bounds_2]
  norm_num

end pullback_submodule_and_distance_bounds

end spectral_character_approximation.arithmetic_geometry_heights
