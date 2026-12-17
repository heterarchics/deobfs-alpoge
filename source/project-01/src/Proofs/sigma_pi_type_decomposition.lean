module

public import Proofs.loc_degree_domination

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_family
variable {A ι P : Type} [Fintype ι] [Fintype P]

open Classical in
def pair_shift (a : ι → weighted_family A) (i : ι) (y : ∀ l, (a i).X l) : ∀ o, (main_existence_theorem_homogeneous_approximation_4 a).X o :=
  Option.rec i fun p => Function.update (fun j (l : (a j).L) => (none : Option ((a j).X l))) i (fun l => some (y l))
    p.1 p.2

section emb
variable {a : ι → weighted_family A} {i j : ι} (y : ∀ l, (a i).X l)

open Classical in
theorem update_family_at_index_tensor_product_filtration (l) : pair_shift a i y (some ⟨i, l⟩) = some (y l) :=
  congrFun (Function.update_self (β := fun j => ∀ l : (a j).L, Option ((a j).X l)) i (fun l => some (y l))
    fun _ _ => none) l

open Classical in
theorem update_family_off_index (h : j ≠ i) (l) : pair_shift a i y (some ⟨j, l⟩) = none :=
  congrFun (Function.update_of_ne (β := fun j => ∀ l : (a j).L, Option ((a j).X l)) h (fun l => some (y l))
    fun _ _ => none) l

theorem sigma_map_eq_iff {z : ∀ o, (main_existence_theorem_homogeneous_approximation_4 a).X o} : z = pair_shift a i y ↔
    z none = i ∧ (∀ j l, j ≠ i → z (some ⟨j, l⟩) = none) ∧ ∀ l, z (some ⟨i, l⟩) = some (y l) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ l h => update_family_off_index y h l, update_family_at_index_tensor_product_filtration y⟩
  · rintro ⟨h₀, h₁, h₂⟩
    funext o
    rcases o with _ | ⟨j, l⟩
    · exact h₀
    · by_cases h : j = i
      · subst h
        exact (h₂ l).trans (update_family_at_index_tensor_product_filtration y l).symm
      · exact (h₁ j l h).trans (update_family_off_index y h l).symm

theorem sigma_map_injective : Function.Injective (pair_shift a i) := fun y y' h => funext fun l =>
  Option.some.inj ((update_family_at_index_tensor_product_filtration y l).symm.trans ((congrFun h (some ⟨i, l⟩)).trans (update_family_at_index_tensor_product_filtration y' l)))

theorem sigma_map_val_preserved : (main_existence_theorem_homogeneous_approximation_4 a).step_integral (pair_shift a i y) = (a i).step_integral y := by
  classical
  have h₁ : ∑ p : Σ j, (a j).L, (main_existence_theorem_homogeneous_approximation_4 a).wt (some p) (pair_shift a i y (some p)) = ∑ l, (a i).wt l (y l) := by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single i fun j h => sum_eq_zero fun l _ => by rw [update_family_off_index y h l]; rfl]
    exact sum_congr rfl fun l _ => by rw [update_family_at_index_tensor_product_filtration y l]; rfl
  refine (add_zero _).trans ((Fintype.sum_option fun o => (main_existence_theorem_homogeneous_approximation_4 a).wt o (pair_shift a i y o)).trans ?_)
  rw [h₁]
  exact add_comm _ _
end emb

theorem pi_T_expand_sigma (a : ι → weighted_family A) (ω : ι × A) (z) :
    (main_existence_theorem_homogeneous_approximation_4 a).T ω z = ∑ y, chi_extended (z = pair_shift a ω.1 y) * (a ω.1).T ω.2 y := by
  refine (prop_indicator_mul_c _).trans ((congrArg _ ((prop_indicator_mul_c _).trans
    (congrArg _ (sum_congr rfl fun _ _ => prop_indicator_mul_c _)))).trans ?_)
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [sigma_map_eq_iff, prop_indicator_and_mul, mul_assoc]
  rfl

theorem pi_T_at_sigma_map (a : ι → weighted_family A) (i : ι) (ω : A) (y) : (main_existence_theorem_homogeneous_approximation_4 a).T (i, ω) (pair_shift a i y) = (a i).T ω y := by
  simp only [pi_T_expand_sigma, sigma_map_injective.eq_iff, sum_indicator_eq_at_symm_indexed_norm_entropy_fiber]

theorem pi_T_nonzero_implies_sigma {a : ι → weighted_family A} {ω : ι × A} {z} (h : (main_existence_theorem_homogeneous_approximation_4 a).T ω z ≠ 0) : ∃ y, z = pair_shift a ω.1 y := by
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero (pi_T_expand_sigma a ω z ▸ h)
  exact ⟨y, prop_indicator_ne_zero_iff.1 (left_ne_zero_of_mul hy)⟩

theorem pi_T_zero_outside_support {a : ι → weighted_family A} {ω : ι × A} {z : ∀ o, (main_existence_theorem_homogeneous_approximation_4 a).X o} (h : z none ≠ ω.1) : (main_existence_theorem_homogeneous_approximation_4 a).T ω z = 0 :=
  not_not.1 fun h' => let ⟨_, hy⟩ := pi_T_nonzero_implies_sigma h'; h (hy ▸ rfl)

theorem pi_T_sum_fiberwise [Fintype A] (a : ι → weighted_family A) (f : ι × A → ℚ) (z : ∀ o, (main_existence_theorem_homogeneous_approximation_4 a).X o) :
    ∑ α, f α * (main_existence_theorem_homogeneous_approximation_4 a).T α z = ∑ ω, f (z none, ω) * (main_existence_theorem_homogeneous_approximation_4 a).T (z none, ω) z := by
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_eq_single (α := ι) (z none) fun i hi => sum_eq_zero fun ω _ => ?_
  rw [pi_T_zero_outside_support hi.symm, mul_zero]

theorem mem_image_sublattice (a : ι → weighted_family A) (i : ι) :
    (fun z y => chi_extended (z = pair_shift a i y)) ∈ kernel_submonoid (main_existence_theorem_homogeneous_approximation_4 a).X (a i).X (main_existence_theorem_homogeneous_approximation_4 a).d (a i).d := by
  refine conjunctive_kernel_mem (main_existence_theorem_homogeneous_approximation_4 a).d (fun o z y => z o = pair_shift a i y o) (fun o _ _ y y' h h' => ?_) fun _ _ => funext_iff
  have e : pair_shift a i y o = pair_shift a i y' o := by
    rcases o with _ | ⟨j, l⟩
    · rfl
    · by_cases hj : j = i
      · subst hj
        rw [update_family_at_index_tensor_product_filtration, update_family_at_index_tensor_product_filtration, h' l rfl]
      · rw [update_family_off_index y hj, update_family_off_index y' hj]
  simp only [e, h o rfl]

theorem pi_loc_at_inclusion (a : ι → weighted_family A) (i : ι) : ((main_existence_theorem_homogeneous_approximation_4 a).reindex_T (Prod.mk i)).Loc (a i) :=
  ⟨_, mem_image_sublattice a i, fun ω z => pi_T_expand_sigma a (i, ω) z, fun _ _ y _ h => (prop_indicator_ne_zero_iff.1 h).symm ▸ (sigma_map_val_preserved y).le⟩

theorem fiber_loc_at_pi_inclusion (a : ι → weighted_family A) (i : ι) : (a i).Loc ((main_existence_theorem_homogeneous_approximation_4 a).reindex_T (Prod.mk i)) := by
  refine Loc.matrix_property_by_entrywise_induction (fun _ => pair_shift a i) (a i).T (fun ω z => pi_T_expand_sigma a (i, ω) z) (kernel_submonoid_symm (mem_image_sublattice a i))
    (fun ω y => ?_) fun ω y y' _ h => ?_
  · simp only [sigma_map_injective.eq_iff, sum_indicator_eq_at_indexed_norm_entropy_fiber]
  · obtain rfl : y' = y := sigma_map_injective (prop_indicator_ne_zero_iff.1 h)
    exact (sigma_map_val_preserved y').ge

theorem Loc.loc_criterion {a : ι → weighted_family A} {e : weighted_family (ι × A)} (n : ∀ i, (∀ l, (a i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, chi_extended (x = n ω.1 y) * (a ω.1).T ω.2 y) (hw : ∀ i y, e.step_integral (n i y) ≤ (a i).step_integral y)
    {J : Type} [Finite J] (z : J → grid_pair) (R : J → (∀ l, e.X l) → (∀ o, (main_existence_theorem_homogeneous_approximation_4 a).X o) → Prop)
    (hR : ∀ j, kernel_well_defined_on_fiber e.d (main_existence_theorem_homogeneous_approximation_4 a).d (z j) (R j)) (h : ∀ i y x, (∀ j, R j x (pair_shift a i y)) ↔ x = n i y) :
    e.Loc (main_existence_theorem_homogeneous_approximation_4 a) := by
  refine Loc.matrix_property_by_entrywise_induction (fun ω => pair_shift a ω.1) (fun ω => (a ω.1).T ω.2) (pi_T_expand_sigma a) (conjunctive_kernel_mem z R hR fun _ _ => Iff.rfl)
    (fun ω x => by simp only [hT, h]) fun ω x y _ hx => ?_
  obtain rfl := (h _ _ _).1 (prop_indicator_ne_zero_iff.1 hx)
  exact (hw _ y).trans (sigma_map_val_preserved y).ge

theorem loc_map_reindex (a : ι → weighted_family A) (g : P → ι) : ((main_existence_theorem_homogeneous_approximation_4 a).reindex_T (Prod.map g id)).Loc (main_existence_theorem_homogeneous_approximation_4 fun p => a (g p)) := by
  refine Loc.loc_criterion (fun p => pair_shift a (g p)) (fun ω => pi_T_expand_sigma a _) (fun _ y => (sigma_map_val_preserved y).le)
    (J := Option ((Σ p, (a (g p)).L) ⊕ Σ i, (a i).L))
    (fun o => o.elim 0 (Sum.elim (fun q => (a (g q.1)).d q.2) fun q => (a q.1).d q.2))
    (fun o z z' => o.elim (z none = g (z' none)) (Sum.elim
      (fun q => z' (some q) = none ∨ z (some ⟨g q.1, q.2⟩) = z' (some q))
      fun q => z (some q) = none ∨ ∃ q' : Σ p, (a (g p)).L, (⟨g q'.1, q'.2⟩ : Σ i, (a i).L) = q ∧
        z' (some q') ≠ none)) ?_ fun p y z => ⟨fun h => (sigma_map_eq_iff y).2 ⟨h none, fun j l hj => ?_, fun l => ?_⟩, ?_⟩
  · rintro (_ | q | q) z₁ z₂ z₁' z₂' h h'
    · exact congrArg₂ (fun (i : ι) p => i = g p) (h none rfl) (h' none rfl)
    · exact congrArg₂ (fun (c c' : Option _) => c' = none ∨ c = c') (h (some ⟨g q.1, q.2⟩) rfl) (h' (some q) rfl)
    · refine congrArg₂ Or (congrArg (· = none) (h (some q) rfl)) (congrArg Exists (funext fun q' => propext ?_))
      refine and_congr_right fun e => ?_
      subst e
      rw [h' (some q') rfl]
  · refine (h (some (.inr ⟨j, l⟩))).resolve_right ?_
    rintro ⟨⟨p', l'⟩, e, kernel_nonzero⟩
    refine kernel_nonzero (update_family_off_index (a := fun p => a (g p)) y (fun hp => hj ?_) l')
    exact (congrArg Sigma.fst e).symm.trans (congrArg g hp)
  · have e := update_family_at_index_tensor_product_filtration (a := fun p => a (g p)) y l
    exact ((h (some (.inl ⟨p, l⟩))).resolve_left fun e' => by cases e.symm.trans e').trans e
  · rintro rfl (_ | ⟨p', l⟩ | ⟨j, l⟩)
    · rfl
    · by_cases hp : p' = p
      · subst hp
        exact Or.inr ((update_family_at_index_tensor_product_filtration y l).trans (update_family_at_index_tensor_product_filtration (a := fun p => a (g p)) y l).symm)
      · exact Or.inl (update_family_off_index (a := fun p => a (g p)) y hp l)
    · by_cases hj : j = g p
      · subst hj
        exact Or.inr ⟨⟨p, l⟩, rfl, fun e => by cases (update_family_at_index_tensor_product_filtration (a := fun p => a (g p)) y l).symm.trans e⟩
      · exact Or.inl (update_family_off_index y hj l)

open Classical in
private def matrix_selector {Y Y' : Type} (B : Y → Y' → ℚ) (Q : Y × Y' → Prop) : ℚ :=
  if h : ∃ p, Q p then B h.choose.1 h.choose.2 else 0

private def support_condition_tensor_product_filtration (a : ι → weighted_family A) (i : ι) (z : grid_pair) (x : ∀ o, (main_existence_theorem_homogeneous_approximation_4 a).X o) : Prop :=
  (z = 0 → x none = i) ∧ ∀ l, (a i).d l = z → x (some ⟨i, l⟩) ≠ none

private def simple_adapted_process (a : ι → weighted_family A) (i : ι) (z : grid_pair) (x : ∀ o, (main_existence_theorem_homogeneous_approximation_4 a).X o) (y : ∀ l, (a i).X l) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = some (y l)

private def fiber_support_disjoint (a : ι → weighted_family A) (i : ι) (z : grid_pair) (x : ∀ o, (main_existence_theorem_homogeneous_approximation_4 a).X o) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = none

private def fiberwise_bilinear_form (a a' : ι → weighted_family A) (i : ι) (B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ) (z : grid_pair)
    (x : ∀ o, (main_existence_theorem_homogeneous_approximation_4 a).X o) (x' : ∀ o, (main_existence_theorem_homogeneous_approximation_4 a').X o) : ℚ :=
  chi_extended (support_condition_tensor_product_filtration a' i z x') * matrix_selector B (fun p => simple_adapted_process a i z x p.1 ∧ simple_adapted_process a' i z x' p.2) +
    chi_extended (¬support_condition_tensor_product_filtration a' i z x') * chi_extended (fiber_support_disjoint a i z x)

section factor
variable {a a' : ι → weighted_family A} {i : ι} {B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ} {z : grid_pair}

private theorem fiber_predicates_well_defined {x₁ x₂ : ∀ o, (main_existence_theorem_homogeneous_approximation_4 a).X o} (h : ∀ o, (main_existence_theorem_homogeneous_approximation_4 a).d o = z → x₁ o = x₂ o) :
    support_condition_tensor_product_filtration a i z x₁ = support_condition_tensor_product_filtration a i z x₂ ∧ simple_adapted_process a i z x₁ = simple_adapted_process a i z x₂ ∧ fiber_support_disjoint a i z x₁ = fiber_support_disjoint a i z x₂ := by
  have e (c : ∀ l, Option ((a i).X l) → Prop) : (∀ l, (a i).d l = z → c l (x₁ (some ⟨i, l⟩))) ↔
      ∀ l, (a i).d l = z → c l (x₂ (some ⟨i, l⟩)) :=
    forall_congr' fun l => imp_congr_right fun hl => by rw [h (some ⟨i, l⟩) hl]
  exact ⟨propext (and_congr (imp_congr_right fun hz => by rw [h none hz.symm]) (e fun _ c => c ≠ none)),
    funext fun y => propext (e fun l c => c = some (y l)), propext (e fun _ c => c = none)⟩

private theorem fiberwise_form_is_bilinear : kernel_well_defined_on_fiber (main_existence_theorem_homogeneous_approximation_4 a).d (main_existence_theorem_homogeneous_approximation_4 a').d z (fiberwise_bilinear_form a a' i B z) := fun _ _ _ _ h h' => by
  rw [fiberwise_bilinear_form, fiberwise_bilinear_form, (fiber_predicates_well_defined h').1, (fiber_predicates_well_defined h').2.1, (fiber_predicates_well_defined h).2.1,
    (fiber_predicates_well_defined h).2.2]

private theorem fiber_form_off_diagonal {j : ι} (hj : i ≠ j) (hz : z = 0 ∨ ∃ l, (a' i).d l = z) (x) (y') :
    fiberwise_bilinear_form a a' i B z x (pair_shift a' j y') = chi_extended (fiber_support_disjoint a i z x) := by
  have h : ¬support_condition_tensor_product_filtration a' i z (pair_shift a' j y') := fun h =>
    hz.elim (fun hz => hj (h.1 hz).symm) fun ⟨l, hl⟩ => h.2 l hl (update_family_off_index y' hj l)
  rw [fiberwise_bilinear_form, prop_indicator_false h, prop_indicator_true h, zero_mul, zero_add, one_mul]

private theorem fiber_form_diagonal_evaluation (x) (y' : ∀ l, (a' i).X l) : fiberwise_bilinear_form a a' i B z x (pair_shift a' i y') =
    matrix_selector B fun p => simple_adapted_process a i z x p.1 ∧ simple_adapted_process a' i z (pair_shift a' i y') p.2 := by
  have h : support_condition_tensor_product_filtration a' i z (pair_shift a' i y') := ⟨fun _ => rfl, fun l _ e => by cases (update_family_at_index_tensor_product_filtration y' l).symm.trans e⟩
  rw [fiberwise_bilinear_form, prop_indicator_true h, prop_indicator_false (not_not.2 h), zero_mul, add_zero, one_mul]

private theorem fiber_form_recovers_B (hB : kernel_well_defined_on_fiber (a i).d (a' i).d z B) (y) (y') :
    fiberwise_bilinear_form a a' i B z (pair_shift a i y) (pair_shift a' i y') = B y y' := by
  have h : ∃ p : (∀ l, (a i).X l) × ∀ l, (a' i).X l, simple_adapted_process a i z (pair_shift a i y) p.1 ∧ simple_adapted_process a' i z (pair_shift a' i y') p.2 :=
    ⟨(y, y'), fun l _ => update_family_at_index_tensor_product_filtration y l, fun l _ => update_family_at_index_tensor_product_filtration y' l⟩
  refine (fiber_form_diagonal_evaluation _ y').trans ((dite_eq_left h).trans (hB _ _ _ _ (fun l hl => ?_) fun l hl => ?_))
  · exact Option.some.inj ((h.choose_spec.1 l hl).symm.trans (update_family_at_index_tensor_product_filtration y l))
  · exact Option.some.inj ((h.choose_spec.2 l hl).symm.trans (update_family_at_index_tensor_product_filtration y' l))

private theorem nonzero_fiber_form_implies_nonzero_section {x} {y'} (h : fiberwise_bilinear_form a a' i B z x (pair_shift a' i y') ≠ 0) {l}
    (hl : (a i).d l = z) : ∃ c, x (some ⟨i, l⟩) = some c := by
  by_contra hc
  exact h ((fiber_form_diagonal_evaluation x y').trans (dite_eq_right fun ⟨p, hp, _⟩ => hc ⟨_, hp l hl⟩))
end factor

theorem of_pointwise_tensor_product_filtration_2 {a a' : ι → weighted_family A} (h : ∀ i, (a i).auxiliary_data_spectral_sl2_analytic (a' i)) : (main_existence_theorem_homogeneous_approximation_4 a).auxiliary_data_spectral_sl2_analytic (main_existence_theorem_homogeneous_approximation_4 a') := by
  rintro (_ | ⟨i, l⟩)
  · exact Or.inl rfl
  · exact (h i l).imp_right fun ⟨l', hl⟩ => ⟨some ⟨i, l'⟩, hl⟩

theorem Loc_of_pointwise {a a' : ι → weighted_family A} (ho : ∀ i, (a i).auxiliary_data_spectral_sl2_analytic (a' i)) (h : ∀ i, (a i).Loc (a' i)) :
    (main_existence_theorem_homogeneous_approximation_4 a).Loc (main_existence_theorem_homogeneous_approximation_4 a') := by
  classical
  choose K hK hT hw using h
  let Z : ι → Finset grid_pair := fun i => insert 0 (univ.image (a' i).d)
  have morphism_evaluation_at_points (i z) : z ∈ Z i ↔ z = 0 ∨ ∃ l, (a' i).d l = z := by simp [Z]
  choose B hB h_param_ineq using fun i => kernel_submonoid_factorization (hK i) (Z i) ((morphism_evaluation_at_points i 0).2 (Or.inl rfl)) (fun l => (morphism_evaluation_at_points i _).2 (ho i l))
    fun l => (morphism_evaluation_at_points i _).2 (Or.inr ⟨l, rfl⟩)
  let L : (∀ o, (main_existence_theorem_homogeneous_approximation_4 a).X o) → (∀ o, (main_existence_theorem_homogeneous_approximation_4 a').X o) → ℚ := fun x x' =>
    chi_extended ((x none : ι) = x' none) * ∏ i, ∏ z ∈ Z i, fiberwise_bilinear_form a a' i (B i z) z x x'
  have hL : L ∈ kernel_submonoid (main_existence_theorem_homogeneous_approximation_4 a).X (main_existence_theorem_homogeneous_approximation_4 a').X (main_existence_theorem_homogeneous_approximation_4 a).d (main_existence_theorem_homogeneous_approximation_4 a').d :=
    kernel_submonoid_mul_closed (kernel_well_defined_on_fiber.mem_2 (z := 0) fun _ _ _ _ h h' => by rw [h none rfl, h' none rfl])
      (kernel_submonoid_finprod_closed _ fun i _ => kernel_submonoid_finprod_closed _ fun z _ => fiberwise_form_is_bilinear.mem_2)
  have h_next_component (i y y') : L (pair_shift a i y) (pair_shift a' i y') = K i y y' := by
    refine (congrArg₂ (· * ·) (prop_indicator_true rfl) (Fintype.prod_eq_single i fun j hj => prod_eq_one fun z hz => ?_)).trans ?_
    · exact (fiber_form_off_diagonal hj ((morphism_evaluation_at_points j z).1 hz) _ _).trans (prop_indicator_true fun l _ => update_family_off_index y hj l)
    · rw [one_mul, h_param_ineq]
      exact prod_congr rfl fun z _ => fiber_form_recovers_B (hB i z) y y'
  have hsupp (i x y') (h : L x (pair_shift a' i y') ≠ 0) : ∃ y, x = pair_shift a i y := by
    have hf (j l) := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul h) j (mem_univ j)) _
      ((morphism_evaluation_at_points j _).2 (ho j l))
    choose y hy using fun l => nonzero_fiber_form_implies_nonzero_section (hf i l) rfl
    refine ⟨y, (sigma_map_eq_iff y).2 ⟨prop_indicator_ne_zero_iff.1 (left_ne_zero_of_mul h), fun j l hj => ?_, hy⟩⟩
    exact prop_indicator_ne_zero_iff.1 ((fiber_form_off_diagonal hj (ho j l) x y').symm.trans_ne (hf j l)) l rfl
  refine Loc.matrix_property_by_entrywise_induction (fun ω => pair_shift a' ω.1) (fun ω => (a' ω.1).T ω.2) (pi_T_expand_sigma a') hL (fun ω x => ?_)
    fun ω x y' h h' => ?_
  · by_cases hx : ∃ y, x = pair_shift a ω.1 y
    · obtain ⟨y, rfl⟩ := hx
      simp only [h_next_component, ← hT]
      exact pi_T_at_sigma_map a ω.1 ω.2 y
    · rw [not_not.1 (mt pi_T_nonzero_implies_sigma hx)]
      exact (sum_eq_zero fun y' _ => by rw [not_not.1 (mt (hsupp _ x y') hx), zero_mul]).symm
  · obtain ⟨y, rfl⟩ := hsupp _ _ _ h'
    rw [sigma_map_val_preserved, sigma_map_val_preserved]
    exact hw _ _ y y' h (h_next_component _ y y' ▸ h')

theorem of_pointwise_tensor_product_filtration_3 {a a' : ι → weighted_family A} (h : ∀ i, (a i).structure_dominance_transitive_closure (a' i)) : (main_existence_theorem_homogeneous_approximation_4 a).structure_dominance_transitive_closure (main_existence_theorem_homogeneous_approximation_4 a') :=
  Relation.ReflTransGen.lift main_existence_theorem_homogeneous_approximation_4 (fun _ _ h => iff_degree_and_Loc.2 ⟨of_pointwise_tensor_product_filtration_2 fun i => (iff_degree_and_Loc.1 (h i)).1,
    Loc_of_pointwise (fun i => (iff_degree_and_Loc.1 (h i)).1) fun i => (iff_degree_and_Loc.1 (h i)).2⟩) _ _
    (reflexive_trans_gen_pointwise (r := fun _ => matrix_reduction_relation) (fun _ => matrix_reduction_relation.Le_refl) h)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weighted_family
