module

public import Proofs.local_degree_domination

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_family
variable {A ι P : Type} [Fintype ι] [Fintype P]

open Classical in
def pair_shift (a : ι → weighted_family A) (i : ι) (y : ∀ l, (a i).X l) : ∀ o, (block_diagonal_matrix_house_bound_infrastructure a).X o :=
  Option.rec i fun p =>
    Function.update (fun j (l : (a j).L) => (none : Option ((a j).X l))) i (fun l => some (y l))
      p.1 p.2

section emb
variable {a : ι → weighted_family A} {i j : ι} (y : ∀ l, (a i).X l)

open Classical in
theorem update_at_index_gives_value (l) : pair_shift a i y (some ⟨i, l⟩) = some (y l) := by
  simp [pair_shift]; rfl

open Classical in
theorem update_off_index_is_none (h : j ≠ i) (l) : pair_shift a i y (some ⟨j, l⟩) = none := by
  simp [pair_shift, Function.update_of_ne h]; rfl

theorem section_characterization {z : ∀ o, (block_diagonal_matrix_house_bound_infrastructure a).X o} : z = pair_shift a i y ↔
    z none = i ∧ (∀ j l, j ≠ i → z (some ⟨j, l⟩) = none) ∧ ∀ l, z (some ⟨i, l⟩) = some (y l) := by
  refine ⟨by rintro rfl; exact ⟨rfl, fun j l h => update_off_index_is_none y h l, update_at_index_gives_value y⟩, fun ⟨h0, h1, h2⟩ => ?_⟩
  funext o
  rcases o with _ | ⟨j, l⟩
  · exact h0
  rcases eq_or_ne j i with rfl | h
  · rw [h2, update_at_index_gives_value]
  · rw [h1 j l h, update_off_index_is_none y h]

theorem section_construction_injective : Function.Injective (pair_shift a i) := by
  exact fun y y' h => funext fun l =>
    Option.some_injective _ ((update_at_index_gives_value y l).symm.trans ((congrFun h _).trans (update_at_index_gives_value y' l)))

theorem section_projection_matches_fiber : (block_diagonal_matrix_house_bound_infrastructure a).step_integral (pair_shift a i y) = (a i).step_integral y := by
  show ∑ o : Option (Σ j, (a j).L), (block_diagonal_matrix_house_bound_infrastructure a).wt o (pair_shift a i y o) + 0 = _
  rw [Fintype.sum_option, Fintype.sum_sigma, sum_eq_single i (fun j _ h => sum_eq_zero fun l _ =>
    (congrArg ((block_diagonal_matrix_house_bound_infrastructure a).wt _) (update_off_index_is_none y h l)).trans rfl) (by simp), add_zero, add_comm]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun l _ => (congrArg ((block_diagonal_matrix_house_bound_infrastructure a).wt _) (update_at_index_gives_value y l)).trans rfl) rfl
end emb

theorem fiber_sum_decomposition_tensor_product_filtration (a : ι → weighted_family A) (ω : ι × A) (z) :
    (block_diagonal_matrix_house_bound_infrastructure a).T ω z = ∑ y, Z_F_family (z = pair_shift a ω.1 y) * (a ω.1).T ω.2 y := by
  simp only [section_characterization, indicator_conjunction_multiplicative, mul_assoc]
  simp only [block_diagonal_matrix_house_bound_infrastructure, flat_instance_indexed_norm_entropy_fiber.marginalize_to_index, indicator_mul_rational, mul_sum]

theorem bundle_T_apply (a : ι → weighted_family A) (i : ι) (ω : A) (y) :
    (block_diagonal_matrix_house_bound_infrastructure a).T (i, ω) (pair_shift a i y) = (a i).T ω y := by
  rw [fiber_sum_decomposition_tensor_product_filtration]; simp only [section_construction_injective.eq_iff, sum_indicator_singleton_left]

theorem bundle_T_nonzero_surjective {a : ι → weighted_family A} {ω : ι × A} {z} (h : (block_diagonal_matrix_house_bound_infrastructure a).T ω z ≠ 0) :
    ∃ y, z = pair_shift a ω.1 y := by
  rw [fiber_sum_decomposition_tensor_product_filtration] at h
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨y, indicator_nonzero_iff.1 (left_ne_zero_of_mul hy)⟩

theorem bundle_T_vanishes_off_diagonal {a : ι → weighted_family A} {ω : ι × A} {z : ∀ o, (block_diagonal_matrix_house_bound_infrastructure a).X o} (h : z none ≠ ω.1) :
    (block_diagonal_matrix_house_bound_infrastructure a).T ω z = 0 := by
  exact if_neg h

theorem bundle_T_sum_reduction [Fintype A] (a : ι → weighted_family A) (f : ι × A → ℚ) (z : ∀ o, (block_diagonal_matrix_house_bound_infrastructure a).X o) :
    ∑ α, f α * (block_diagonal_matrix_house_bound_infrastructure a).T α z = ∑ ω, f (z none, ω) * (block_diagonal_matrix_house_bound_infrastructure a).T (z none, ω) z := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_single (show ι from z none) (fun b _ hb => sum_eq_zero fun ω _ => by
    rw [bundle_T_vanishes_off_diagonal (ω := (b, ω)) (Ne.symm hb), mul_zero]) fun h => absurd (mem_univ _) h

theorem mem_image_sublattice (a : ι → weighted_family A) (i : ι) :
    (fun z y => Z_F_family (z = pair_shift a i y)) ∈ kernel_submonoid (block_diagonal_matrix_house_bound_infrastructure a).X (a i).X (block_diagonal_matrix_house_bound_infrastructure a).d (a i).d := by
  refine kernel_contains_indicator_of_intersection (block_diagonal_matrix_house_bound_infrastructure a).d (fun o z y => z o = pair_shift a i y o) (fun o x₁ x₂ y₁ y₂ h h' => ?_)
    fun _ _ => funext_iff
  have : pair_shift a i y₁ o = pair_shift a i y₂ o := by
    rcases o with _ | ⟨j, l⟩
    · rfl
    rcases eq_or_ne j i with rfl | hj
    · rw [update_at_index_gives_value, update_at_index_gives_value, h' l rfl]
    · rw [update_off_index_is_none _ hj, update_off_index_is_none _ hj]
  dsimp only
  rw [h o rfl, this]

theorem bundle_fiber_loc (a : ι → weighted_family A) (i : ι) : ((block_diagonal_matrix_house_bound_infrastructure a).preimage_2 (Prod.mk i)).Loc (a i) := by
  exact ⟨_, mem_image_sublattice a i, fun ω z => fiber_sum_decomposition_tensor_product_filtration a (i, ω) z, fun ω z y _ h => by
    obtain rfl := indicator_nonzero_iff.1 h; exact (section_projection_matches_fiber y).le⟩

theorem fiber_local_at_bundle_fiber (a : ι → weighted_family A) (i : ι) : (a i).Loc ((block_diagonal_matrix_house_bound_infrastructure a).preimage_2 (Prod.mk i)) := by
  refine Loc.loc_criterion_via_finite_decomposition (P := fun _ => ∀ l, (a i).X l) (fun _ => pair_shift a i) (fun ω => (a i).T ω)
    (fun ω => fiber_sum_decomposition_tensor_product_filtration a (i, ω)) (kernel_swap (mem_image_sublattice a i)) (fun ω x => ?_) fun ω x y _ h => ?_
  · simp only [section_construction_injective.eq_iff, sum_indicator_singleton_right]
  · obtain rfl := section_construction_injective (indicator_nonzero_iff.1 h); exact (section_projection_matches_fiber _).ge

theorem Loc.Loc_of_bundle_data {a : ι → weighted_family A} {e : weighted_family (ι × A)} (n : ∀ i, (∀ l, (a i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, Z_F_family (x = n ω.1 y) * (a ω.1).T ω.2 y)
    (hw : ∀ i y, e.step_integral (n i y) ≤ (a i).step_integral y)
    {J : Type} [Finite J] (z : J → euclidean_plane) (R : J → (∀ l, e.X l) → (∀ o, (block_diagonal_matrix_house_bound_infrastructure a).X o) → Prop)
    (hR : ∀ j, kernel_well_defined_on_fibers_weight_system_pairing e.d (block_diagonal_matrix_house_bound_infrastructure a).d (z j) (R j))
    (h : ∀ i y x, (∀ j, R j x (pair_shift a i y)) ↔ x = n i y) :
    e.Loc (block_diagonal_matrix_house_bound_infrastructure a) := by
  refine Loc.loc_criterion_via_finite_decomposition (P := fun ω => ∀ l, (a ω.1).X l) (fun ω => pair_shift a ω.1) (fun ω => (a ω.1).T ω.2)
    (fiber_sum_decomposition_tensor_product_filtration a) (kernel_contains_indicator_of_intersection z R hR fun _ _ => Iff.rfl) (fun ω x => ?_) fun ω x y _ hK => ?_
  · rw [hT]; simp only [h]
  · obtain rfl := (h _ _ _).1 (indicator_nonzero_iff.1 hK); exact (hw _ y).trans (section_projection_matches_fiber y).ge

theorem bundle_map_loc (a : ι → weighted_family A) (g : P → ι) :
    ((block_diagonal_matrix_house_bound_infrastructure a).preimage_2 (Prod.map g id)).Loc (block_diagonal_matrix_house_bound_infrastructure fun p => a (g p)) := by
  refine Loc.Loc_of_bundle_data (fun p => pair_shift a (g p)) (fun ω => fiber_sum_decomposition_tensor_product_filtration a _) (fun p y => (section_projection_matches_fiber y).le)
    (fun j : Option ((Σ p, (a (g p)).L) ⊕ Σ i, (a i).L) =>
      j.elim 0 (Sum.elim (fun q => (a (g q.1)).d q.2) fun q => (a q.1).d q.2))
    (fun j x z => match j with
      | none => x none = g (z none)
      | some (.inl q) => z (some q) = none ∨ x (some ⟨g q.1, q.2⟩) = z (some q)
      | some (.inr q) =>
        x (some q) = none ∨ ∃ p l, (⟨g p, l⟩ : Σ i, (a i).L) = q ∧ z (some ⟨p, l⟩) ≠ none)
    ?_ fun p y x => ?_
  · rintro (_ | ⟨p, l⟩ | ⟨i, l⟩) x₁ x₂ z₁ z₂ hx hz <;> dsimp only
    · rw [hx none rfl, hz none rfl]
    · rw [hz (some ⟨p, l⟩) rfl, hx (some ⟨g p, l⟩) rfl]
    · rw [hx (some ⟨i, l⟩) rfl]
      exact propext (or_congr_right (exists_congr fun p => exists_congr fun l' =>
        and_congr_right fun h => by cases h; rw [hz (some ⟨p, l'⟩) rfl]))
  refine Iff.trans ?_ (section_characterization (z := x) y).symm
  refine ⟨fun H => ⟨H none, fun i l hi => ?_, fun l => ?_⟩, fun ⟨h0, h1, h2⟩ => ?_⟩
  · obtain h | ⟨q, l', he, hn⟩ := H (some (.inr ⟨i, l⟩))
    · exact h
    rcases eq_or_ne q p with rfl | hq
    · exact absurd (congrArg Sigma.fst he).symm hi
    · exact absurd (update_off_index_is_none (a := fun p => a (g p)) y hq l') hn
  · obtain h | h := H (some (.inl ⟨p, l⟩)) <;> rw [update_at_index_gives_value] at h
    · exact absurd h (Option.some_ne_none _)
    · exact h
  rintro (_ | ⟨q, l⟩ | ⟨i, l⟩)
  · exact h0
  · rcases eq_or_ne q p with rfl | hq
    · exact Or.inr (by rw [update_at_index_gives_value]; exact h2 l)
    · exact Or.inl (update_off_index_is_none (a := fun p => a (g p)) y hq l)
  · by_cases hi : i = g p
    · subst hi; exact Or.inr ⟨p, l, rfl, by rw [update_at_index_gives_value]; exact Option.some_ne_none _⟩
    · exact Or.inl (h1 i l hi)

open Classical in
private def matrix_selector {Y Y' : Type} (B : Y → Y' → ℚ) (Q : Y × Y' → Prop) : ℚ :=
  if h : ∃ p, Q p then B h.choose.1 h.choose.2 else 0

private def support_condition_tensor_product_filtration (a : ι → weighted_family A) (i : ι) (z : euclidean_plane) (x : ∀ o, (block_diagonal_matrix_house_bound_infrastructure a).X o) : Prop :=
  (z = 0 → x none = i) ∧ ∀ l, (a i).d l = z → x (some ⟨i, l⟩) ≠ none

private def simple_adapted_process (a : ι → weighted_family A) (i : ι) (z : euclidean_plane) (x : ∀ o, (block_diagonal_matrix_house_bound_infrastructure a).X o) (y : ∀ l, (a i).X l) :
    Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = some (y l)

private def fiber_support_disjoint (a : ι → weighted_family A) (i : ι) (z : euclidean_plane) (x : ∀ o, (block_diagonal_matrix_house_bound_infrastructure a).X o) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = none

private def fiber_transition_weight (a a' : ι → weighted_family A) (i : ι)
    (B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ) (z : euclidean_plane)
    (x : ∀ o, (block_diagonal_matrix_house_bound_infrastructure a).X o) (x' : ∀ o, (block_diagonal_matrix_house_bound_infrastructure a').X o) : ℚ :=
  Z_F_family (support_condition_tensor_product_filtration a' i z x') * matrix_selector B (fun p => simple_adapted_process a i z x p.1 ∧ simple_adapted_process a' i z x' p.2) +
    Z_F_family (¬support_condition_tensor_product_filtration a' i z x') * Z_F_family (fiber_support_disjoint a i z x)

section factor
variable {a a' : ι → weighted_family A} {i : ι} {B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ} {z : euclidean_plane}

private theorem fiber_helpers_well_defined {x₁ x₂ : ∀ o, (block_diagonal_matrix_house_bound_infrastructure a).X o} (h : ∀ o, (block_diagonal_matrix_house_bound_infrastructure a).d o = z → x₁ o = x₂ o) :
    support_condition_tensor_product_filtration a i z x₁ = support_condition_tensor_product_filtration a i z x₂ ∧ simple_adapted_process a i z x₁ = simple_adapted_process a i z x₂ ∧
      fiber_support_disjoint a i z x₁ = fiber_support_disjoint a i z x₂ := by
  have e : ∀ l, (a i).d l = z → x₁ (some ⟨i, l⟩) = x₂ (some ⟨i, l⟩) := fun l => h (some ⟨i, l⟩)
  have e0 : z = 0 → x₁ none = x₂ none := fun hz => h none hz.symm
  refine ⟨?_, funext fun y => ?_, ?_⟩ <;> simp +contextual only [support_condition_tensor_product_filtration, simple_adapted_process, fiber_support_disjoint, e, e0]

private theorem fiber_transition_degree_bound : kernel_well_defined_on_fibers_weight_system_pairing (block_diagonal_matrix_house_bound_infrastructure a).d (block_diagonal_matrix_house_bound_infrastructure a').d z (fiber_transition_weight a a' i B z) := by
  intro x₁ x₂ x₁' x₂' h h'
  obtain ⟨-, e₁, e₂⟩ := fiber_helpers_well_defined (i := i) h
  obtain ⟨s, e₁', -⟩ := fiber_helpers_well_defined (i := i) h'
  unfold fiber_transition_weight
  rw [e₁, e₂, s, e₁']

private theorem fiber_transition_off_diagonal {j : ι} (hj : i ≠ j) (hz : z = 0 ∨ ∃ l, (a' i).d l = z)
    (x) (y') :
    fiber_transition_weight a a' i B z x (pair_shift a' j y') = Z_F_family (fiber_support_disjoint a i z x) := by
  have hs : ¬support_condition_tensor_product_filtration a' i z (pair_shift a' j y') := fun ⟨h0, h1⟩ =>
    hz.elim (fun hz => hj (h0 hz).symm) fun ⟨l, hl⟩ => h1 l hl (update_off_index_is_none y' hj l)
  rw [fiber_transition_weight, indicator_false_eq_zero_indexed_norm_entropy_fiber hs, indicator_true_eq_one_indexed_norm_entropy_fiber hs, zero_mul, zero_add, one_mul]

private theorem fiber_transition_diagonal (x) (y' : ∀ l, (a' i).X l) :
    fiber_transition_weight a a' i B z x (pair_shift a' i y') =
    matrix_selector B fun p => simple_adapted_process a i z x p.1 ∧ simple_adapted_process a' i z (pair_shift a' i y') p.2 := by
  have hs : support_condition_tensor_product_filtration a' i z (pair_shift a' i y') :=
    ⟨fun _ => rfl, fun l _ => (update_at_index_gives_value y' l).trans_ne (Option.some_ne_none _)⟩
  rw [fiber_transition_weight, indicator_true_eq_one_indexed_norm_entropy_fiber hs, indicator_false_eq_zero_indexed_norm_entropy_fiber (not_not.2 hs), one_mul, zero_mul, add_zero]

private theorem fiber_transition_on_sections (hB : kernel_well_defined_on_fibers_weight_system_pairing (a i).d (a' i).d z B) (y) (y') :
    fiber_transition_weight a a' i B z (pair_shift a i y) (pair_shift a' i y') = B y y' := by
  have h : ∃ p : _ × _, simple_adapted_process a i z (pair_shift a i y) p.1 ∧ simple_adapted_process a' i z (pair_shift a' i y') p.2 :=
    ⟨(y, y'), fun l _ => update_at_index_gives_value y l, fun l _ => update_at_index_gives_value y' l⟩
  rw [fiber_transition_diagonal, matrix_selector, dif_pos h]
  exact hB _ _ _ _
    (fun l hl => Option.some_injective _ ((h.choose_spec.1 l hl).symm.trans (update_at_index_gives_value y l)))
    fun l hl => Option.some_injective _ ((h.choose_spec.2 l hl).symm.trans (update_at_index_gives_value y' l))

private theorem nonzero_entry_has_some_value {x} {y'} (h : fiber_transition_weight a a' i B z x (pair_shift a' i y') ≠ 0) {l}
    (hl : (a i).d l = z) : ∃ c, x (some ⟨i, l⟩) = some c := by
  rw [fiber_transition_diagonal, matrix_selector] at h
  split_ifs at h with hp
  · exact ⟨_, hp.choose_spec.1 l hl⟩
  · exact absurd rfl h
end factor

theorem map_preserves_subrelation {a a' : ι → weighted_family A} (h : ∀ i, (a i).degree_injection (a' i)) : (block_diagonal_matrix_house_bound_infrastructure a).degree_injection (block_diagonal_matrix_house_bound_infrastructure a') := by
  rintro (_ | ⟨i, l⟩)
  · exact Or.inl rfl
  · exact (h i l).imp id fun ⟨l', h'⟩ => ⟨some ⟨i, l'⟩, h'⟩

theorem map_preserves_loc_relation {a a' : ι → weighted_family A} (ho : ∀ i, (a i).degree_injection (a' i)) (h : ∀ i, (a i).Loc (a' i)) :
    (block_diagonal_matrix_house_bound_infrastructure a).Loc (block_diagonal_matrix_house_bound_infrastructure a') := by
  classical
  choose K hK hT hw using h
  let Z i := insert 0 (univ.image (a' i).d)
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ i l, (a i).d l ∈ Z i := fun i l =>
    mem_insert.2 ((ho i l).imp id fun ⟨l', h⟩ => mem_image.2 ⟨l', mem_univ _, h⟩)
  choose B hB h_param_ineq_2 using fun i => kernel_local_factorization (hK i) (Z i) (mem_insert_self 0 _) (one_point_weighted_sum_probabilistic_independence_bounds i)
    fun l => mem_insert_of_mem (mem_image_of_mem _ (mem_univ l))
  let L (x : ∀ o, (block_diagonal_matrix_house_bound_infrastructure a).X o) (x' : ∀ o, (block_diagonal_matrix_house_bound_infrastructure a').X o) :=
    Z_F_family (x none = x' none) * ∏ i, ∏ z ∈ Z i, fiber_transition_weight a a' i (B i z) z x x'
  have hE : ∀ i y y', L (pair_shift a i y) (pair_shift a' i y') = K i y y' := fun i y y' => by
    have h0 : pair_shift a i y none = pair_shift a' i y' none := rfl
    dsimp only [L]
    rw [h_param_ineq_2, indicator_true_eq_one_indexed_norm_entropy_fiber h0, one_mul,
      prod_eq_single i (fun j _ hj => prod_eq_one fun z hz => ?_) (by simp)]
    · exact prod_congr rfl fun z _ => fiber_transition_on_sections (hB i z) y y'
    · rw [fiber_transition_off_diagonal hj
          ((mem_insert.1 hz).imp id fun h => (mem_image.1 h).imp fun _ h => h.2),
        indicator_true_eq_one_indexed_norm_entropy_fiber (show fiber_support_disjoint a j z (pair_shift a i y) from fun l _ => update_off_index_is_none y hj l)]
  have hL : ∀ i x y', L x (pair_shift a' i y') ≠ 0 → ∃ y, x = pair_shift a i y := fun i x y' hx => by
    simp only [L, mul_ne_zero_iff, prod_ne_zero_iff, indicator_nonzero_iff] at hx
    choose y hy using fun l => nonzero_entry_has_some_value (hx.2 i (mem_univ i) _ (one_point_weighted_sum_probabilistic_independence_bounds i l)) rfl
    refine ⟨y, (section_characterization y).2 ⟨hx.1, fun j l hj => ?_, hy⟩⟩
    have := hx.2 j (mem_univ j) _ (one_point_weighted_sum_probabilistic_independence_bounds j l)
    rw [fiber_transition_off_diagonal hj (ho j l)] at this
    exact indicator_nonzero_iff.1 this l rfl
  refine Loc.loc_criterion_via_finite_decomposition (P := fun ω => ∀ l, (a' ω.1).X l) (fun ω => pair_shift a' ω.1)
    (fun ω => (a' ω.1).T ω.2) (fiber_sum_decomposition_tensor_product_filtration a') (K := L)
    (kernel_closed_under_multiplication (kernel_well_defined_on_fibers_weight_system_pairing.above_mem_C (z := 0) ?_) (kernel_closed_under_finite_product _ fun i _ => kernel_closed_under_finite_product _ fun z _ =>
      (fiber_transition_degree_bound (B := B i z)).above_mem_C)) ?_ ?_
  · intro x₁ x₂ x₁' x₂' h h'
    dsimp only
    rw [h none rfl, h' none rfl]
  · rintro ⟨i, ω⟩ x
    by_cases hx : ∃ y, x = pair_shift a i y
    · obtain ⟨y, rfl⟩ := hx
      rw [bundle_T_apply, hT i ω y]
      exact sum_congr rfl fun y' _ => by rw [hE]
    · rw [show (block_diagonal_matrix_house_bound_infrastructure a).T (i, ω) x = 0 from by_contra fun h0 => hx (bundle_T_nonzero_surjective h0)]
      exact (sum_eq_zero fun y' _ => by rw [not_not.1 (mt (hL i x y') hx), zero_mul]).symm
  · rintro ⟨i, ω⟩ x y' hc hx
    obtain ⟨y, rfl⟩ := hL i x y' hx
    exact (section_projection_matches_fiber y).trans_le ((hw i ω y y' hc ((hE i y y').symm ▸ hx)).trans (section_projection_matches_fiber y').ge)

theorem map_preserves_tensor_product_filtration {a a' : ι → weighted_family A} (h : ∀ i, (a i).structure_dominance_transitive_closure (a' i)) : (block_diagonal_matrix_house_bound_infrastructure a).structure_dominance_transitive_closure (block_diagonal_matrix_house_bound_infrastructure a') := by
  exact (refl_trans_gen_pointwise_lift (fun _ => field_lifting_and_implicit_function.norm_self_le) h).lift block_diagonal_matrix_house_bound_infrastructure fun _ _ hs => step_membership_below.2
    ⟨map_preserves_subrelation fun i => (step_membership_below.1 (hs i)).1,
      map_preserves_loc_relation (fun i => (step_membership_below.1 (hs i)).1) fun i => (step_membership_below.1 (hs i)).2⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_family
