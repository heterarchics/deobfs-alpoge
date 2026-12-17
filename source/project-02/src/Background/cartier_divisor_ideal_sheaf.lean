import Mathlib
import Background.blowup_factorization
import Background.ideal_sheaf_operations
import Background.smooth_subscheme_covering
import Background.affine_space_evaluation
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.scheme_ideal_sheaf_support
import Background.ideal_sheaf_localization_3
import Background.stalk_ideal_germ
import Background.affine_open_neighborhoods
import Background.ideal_sheaf_pullback
import Background.monomial_ideal_sheaf
import Background.normalized_blowup_sequence

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem pow_mem_span_implies_mem_span {R : Type*} [CommRing R] (g h : R)
    (hcan : ∀ (n : ℕ) (z : R), h * z ∈ Ideal.span ({g ^ n} : Set R) →
      z ∈ Ideal.span ({g ^ n} : Set R)) (n m : ℕ) :
    ∀ z : R, h ^ m * z ∈ Ideal.span ({g ^ n} : Set R) → z ∈ Ideal.span ({g ^ n} : Set R) := by
  induction m with
  | zero =>
      intro z hz
      simpa using hz
  | succ m ih =>
      intro z hz
      refine ih z (hcan n (h ^ m * z) ?_)
      have hmul : h * (h ^ m * z) = h ^ (m + 1) * z := by ring
      rw [hmul]
      exact hz

private theorem list_coprime_ideal_intersection_private {R : Type*} [CommRing R] {ι : Type*}
    (f : ι → R) (a : ι → ℕ) :
    ∀ (L : List ι), L.Nodup →
      (∀ i ∈ L, ∀ j ∈ L, i ≠ j → ∀ (n : ℕ) (z : R),
        f j * z ∈ Ideal.span ({f i ^ n} : Set R) → z ∈ Ideal.span ({f i ^ n} : Set R)) →
      ∀ x : R, (∀ i ∈ L, x ∈ Ideal.span ({f i ^ a i} : Set R)) →
        x ∈ Ideal.span ({(L.map (fun i => f i ^ a i)).prod} : Set R) := by
  intro L
  induction L with
  | nil =>
      intro _ _ x _
      rw [List.map_nil, List.prod_nil]
      exact Ideal.mem_span_singleton.mpr (one_dvd x)
  | cons i L ih =>
      intro hL left_cancellation_x x hx
      have h_not_mem_4 : i ∉ L := (List.nodup_cons.mp hL).1
      have hL' : L.Nodup := (List.nodup_cons.mp hL).2
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (hx i (List.mem_cons.mpr (Or.inl rfl)))
      have hy' : ∀ j ∈ L, y ∈ Ideal.span ({f j ^ a j} : Set R) := by
        intro j hj
        have hji : j ≠ i := by
          rintro rfl
          exact h_not_mem_4 hj
        have hxj : x ∈ Ideal.span ({f j ^ a j} : Set R) :=
          hx j (List.mem_cons.mpr (Or.inr hj))
        rw [hy] at hxj
        exact pow_mem_span_implies_mem_span (f j) (f i)
          (left_cancellation_x j (List.mem_cons.mpr (Or.inr hj)) i (List.mem_cons.mpr (Or.inl rfl)) hji)
          (a j) (a i) y hxj
      have w_inductive_hyp := ih hL'
        (fun p hp q hq hpq => left_cancellation_x p (List.mem_cons.mpr (Or.inr hp)) q
          (List.mem_cons.mpr (Or.inr hq)) hpq) y hy'
      have hdvd : (L.map (fun i => f i ^ a i)).prod ∣ y := Ideal.mem_span_singleton.mp w_inductive_hyp
      have h_extra_89 : f i ^ a i * (L.map (fun i => f i ^ a i)).prod ∣ x := by
        rw [hy]
        exact mul_dvd_mul_left _ hdvd
      simp only [List.map_cons, List.prod_cons]
      exact Ideal.mem_span_singleton.mpr h_extra_89

theorem list_coprime_ideal_intersection {R : Type*} [CommRing R] {ι : Type*} (f : ι → R)
    (a : ι → ℕ) (L : List ι) (hL : L.Nodup)
    (left_cancellation_x : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → ∀ (n : ℕ) (z : R),
      f j * z ∈ Ideal.span ({f i ^ n} : Set R) → z ∈ Ideal.span ({f i ^ n} : Set R))
    (x : R) (hx : ∀ i ∈ L, x ∈ Ideal.span ({f i ^ a i} : Set R)) :
    x ∈ Ideal.span ({(L.map (fun i => f i ^ a i)).prod} : Set R) :=
  list_coprime_ideal_intersection_private f a L hL left_cancellation_x x hx

variable {X : Scheme.{u}}

theorem ideal_sheaf_data_one_eval_top (x : X) : stalk_ideal (1 : X.IdealSheafData) x = ⊤ := by
  have h := stalk_map_mul (1 : X.IdealSheafData) (⊤ : X.IdealSheafData) x
  rw [one_mul, stalk_ideal_top_is_top] at h
  refine le_antisymm le_top ?_
  rw [h]
  exact Ideal.mul_le.mpr (fun r hr s _ => Ideal.mul_mem_right s _ hr)

theorem ideal_sheaf_data_prod_eval (L : List X.IdealSheafData) (x : X) :
    stalk_ideal L.prod x = (L.map (fun I => stalk_ideal I x)).prod := by
  induction L with
  | nil =>
      rw [List.prod_nil, List.map_nil, List.prod_nil, ideal_sheaf_data_one_eval_top x, Ideal.one_eq_top]
  | cons J L ih =>
      rw [List.prod_cons, stalk_map_mul, ih, List.map_cons, List.prod_cons]

variable {k : Type u} [Field k]

@[reducible]
def is_effectively_cartier_divisor (p : X ⟶ Spec (CommRingCat.of k)) (D : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : tale_chart_data p U n),
    ideal_sheaf_data_restrict D U = ⊤ ∨ ∃ j : Fin n, ideal_sheaf_data_restrict D U = c.pullback_ideal {j}

theorem member_implies_effectively_cartier (p : X ⟶ Spec (CommRingCat.of k))
    (E : List X.IdealSheafData) (hE : tale_covering_condition p E) (D : X.IdealSheafData) (hD : D ∈ E) :
    is_effectively_cartier_divisor p D := by
  obtain ⟨i, hi, zmod_divide_by_p⟩ := List.getElem_of_mem hD
  obtain ⟨-, hpos⟩ := (tale_covering_condition_iff p E).mp hE
  intro x
  obtain ⟨U, hxU, m, c, a, -, hnone, hsome⟩ := locally_split_by_chart.elim_2 (hpos x)
  refine ⟨U, hxU, m, c, ?_⟩
  cases hai : a i with
  | none =>
      left
      have h := hnone i hi hai
      rwa [zmod_divide_by_p] at h
  | some t =>
      right
      refine ⟨t, ?_⟩
      have h := hsome i hi t hai
      rwa [zmod_divide_by_p] at h

def ideal_sheaf_order_at_irreducible (I : X.IdealSheafData) {C : Set X} (hC : IsIrreducible C) : ℕ :=
  (ideal_sheaf_order I hC.genericPoint).toNat

theorem ideal_sheaf_order_at_irreducible_unfold (I : X.IdealSheafData) {C : Set X} (hC : IsIrreducible C) :
    ideal_sheaf_order_at_irreducible I hC = (ideal_sheaf_order I hC.genericPoint).toNat := rfl

theorem irreducible_dim_eq_generic_point_dim [IsLocallyNoetherian X] {D I : X.IdealSheafData} {C : Set X}
    (hC : maximal_irreducible_in_support D C) (hI : gen_generic_preservation I) :
    (ideal_sheaf_order_at_irreducible I hC.isIrreducible : ℕ∞) = ideal_sheaf_order I hC.isIrreducible.genericPoint := by
  have h : ideal_sheaf_order I hC.isIrreducible.genericPoint ≠ ⊤ :=
    hC.generic_point_stalk_proper I hI
  rw [ideal_sheaf_order_at_irreducible_unfold, ENat.natCast_toNat h]

def twisted_vanishing_ideal (I D : X.IdealSheafData) (C : Set X) : X.IdealSheafData :=
  letI : Decidable (maximal_irreducible_in_support D C) := Classical.propDecidable _
  if h : maximal_irreducible_in_support D C then
    Scheme.IdealSheafData.vanishingIdeal (⟨C, h.is_closed_step_in_domain⟩ : TopologicalSpace.Closeds ↥X) ^
      ideal_sheaf_order_at_irreducible I h.isIrreducible
  else ⊤

theorem twisted_vanishing_ideal_of_not_irreducible (I D : X.IdealSheafData) {C : Set X}
    (h : ¬ maximal_irreducible_in_support D C) : twisted_vanishing_ideal I D C = ⊤ :=
  @dif_neg (maximal_irreducible_in_support D C) (Classical.propDecidable (maximal_irreducible_in_support D C)) h
    X.IdealSheafData _ _

theorem twisted_vanishing_ideal_of_irreducible (I D : X.IdealSheafData) {C : Set X}
    (h : maximal_irreducible_in_support D C) :
    twisted_vanishing_ideal I D C =
      Scheme.IdealSheafData.vanishingIdeal (⟨C, h.is_closed_step_in_domain⟩ : TopologicalSpace.Closeds ↥X) ^
        ideal_sheaf_order_at_irreducible I h.isIrreducible := by
  unfold twisted_vanishing_ideal
  exact dif_pos h

theorem twisted_vanishing_ideal_outside_support (I D : X.IdealSheafData) (C : Set X) {x : X}
    (hx : x ∉ C) : stalk_ideal (twisted_vanishing_ideal I D C) x = ⊤ := by
  by_cases hC : maximal_irreducible_in_support D C
  · have htop : stalk_ideal (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hC.is_closed_step_in_domain⟩ : TopologicalSpace.Closeds ↥X)) x = ⊤ := by
      by_contra h
      have hmem : x ∈ ((Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.is_closed_step_in_domain⟩ : TopologicalSpace.Closeds ↥X)).support : Set ↥X) :=
        (mem_support_iff_stalk_ne_top _ x).mpr h
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hmem
      exact hx hmem
    rw [twisted_vanishing_ideal_of_irreducible I D hC, stalk_map_pow, htop, ← Ideal.one_eq_top,
      one_pow]
  · rw [twisted_vanishing_ideal_of_not_irreducible I D hC, stalk_ideal_top_is_top]

theorem twisted_vanishing_ideal_stalk_at_point_in_C [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) {D : X.IdealSheafData}
    (hD : is_effectively_cartier_divisor p D) {C : Set X} (hC : maximal_irreducible_in_support D C) {x : X}
    (hx : x ∈ C) :
    stalk_ideal (twisted_vanishing_ideal I D C) x =
      stalk_ideal D x ^ ideal_sheaf_order_at_irreducible I hC.isIrreducible := by
  rw [twisted_vanishing_ideal_of_irreducible I D hC, stalk_map_pow,
    hC.stalk_equality_on_distinguished_set p hD x hx]

def irreducible_components_finset [TopologicalSpace.NoetherianSpace ↥X] (D : X.IdealSheafData) :
    Finset (Set X) :=
  (finite_collection_of_distinguished_sets D).toFinset

def intersection_of_twisted_vanishing_ideals [TopologicalSpace.NoetherianSpace ↥X] (I D : X.IdealSheafData) :
    X.IdealSheafData :=
  (irreducible_components_finset D).inf (fun C => twisted_vanishing_ideal I D C)

theorem intersection_of_twisted_vanishing_ideals_unfold [TopologicalSpace.NoetherianSpace ↥X] (I D : X.IdealSheafData) :
    intersection_of_twisted_vanishing_ideals I D = (irreducible_components_finset D).inf (fun C => twisted_vanishing_ideal I D C) := rfl

private theorem ideal_sheaf_mul_le_left_ideal_sheaf_smooth_resolution_4 (a b : X.IdealSheafData) : a * b ≤ a := by
  rw [ideal_sheaf_le_iff_pointwise]
  intro x
  rw [stalk_map_mul]
  exact Ideal.mul_le.mpr fun r hr s _ => Ideal.mul_mem_right s _ hr

private theorem ideal_sheaf_mul_le_right_ideal_sheaf_smooth_resolution_4 (a b : X.IdealSheafData) : a * b ≤ b := by
  rw [ideal_sheaf_le_iff_pointwise]
  intro x
  rw [stalk_map_mul]
  exact Ideal.mul_le.mpr fun r _ s hs => Ideal.mul_mem_left _ r hs

private theorem ideal_sheaf_inf_stalk_top_of_both_top (a b : X.IdealSheafData) (x : X)
    (ha : stalk_ideal a x = ⊤) (hb : stalk_ideal b x = ⊤) :
    stalk_ideal (a ⊓ b) x = ⊤ := by
  refine le_antisymm le_top ?_
  have hmono := stalk_ideal_monotone
    (le_inf (ideal_sheaf_mul_le_left_ideal_sheaf_smooth_resolution_4 a b) (ideal_sheaf_mul_le_right_ideal_sheaf_smooth_resolution_4 a b)) x
  rw [stalk_map_mul, ha, hb] at hmono
  have htop : (⊤ : Ideal (X.presheaf.stalk x)) * ⊤ = ⊤ := by
    rw [← Ideal.one_eq_top, one_mul]
  rwa [htop] at hmono

private theorem ideal_sheaf_finset_inf_stalk_top {β : Type u} (f : β → X.IdealSheafData) (x : X)
    (s : Finset β) : (∀ b ∈ s, stalk_ideal (f b) x = ⊤) → stalk_ideal (s.inf f) x = ⊤ := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.inf_empty]
    exact stalk_ideal_top_is_top x
  · intro a t ha ih hs
    rw [Finset.inf_insert]
    exact ideal_sheaf_inf_stalk_top_of_both_top _ _ x (hs a (Finset.mem_insert_self a t))
      (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))

theorem intersection_twisted_vanishing_outside_support [TopologicalSpace.NoetherianSpace ↥X]
    (I D : X.IdealSheafData) {x : X} (hx : x ∉ (D.support : Set X)) :
    stalk_ideal (intersection_of_twisted_vanishing_ideals I D) x = ⊤ := by
  rw [intersection_of_twisted_vanishing_ideals_unfold]
  refine ideal_sheaf_finset_inf_stalk_top (fun C => twisted_vanishing_ideal I D C) x
    (irreducible_components_finset D) ?_
  intro C hC
  have h_image_in_r : maximal_irreducible_in_support D C :=
    (Set.Finite.mem_toFinset (finite_collection_of_distinguished_sets D)).mp hC
  exact twisted_vanishing_ideal_outside_support I D C (fun hxC => hx (h_image_in_r.h_subset_support hxC))

private theorem list_prod_le_each_member :
    ∀ (L : List X.IdealSheafData) (a : X.IdealSheafData), a ∈ L → L.prod ≤ a := by
  intro L
  induction L with
  | nil =>
      intro a ha
      simp at ha
  | cons b L ih =>
      intro a ha
      rw [List.prod_cons]
      rcases List.mem_cons.mp ha with h | h
      · rw [h]
        exact ideal_sheaf_mul_le_left_ideal_sheaf_smooth_resolution_4 _ _
      · exact le_trans (ideal_sheaf_mul_le_right_ideal_sheaf_smooth_resolution_4 _ _) (ih a h)

private theorem list_map_prod_eq_one_of_all_one {α : Type*} {M : Type*} [CommMonoid M]
    (g : α → M) (L : List α) (h : ∀ b ∈ L, g b = 1) : (L.map g).prod = 1 :=
  List.prod_eq_one fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact h a ha

private theorem prod_map_eq_single_when_others_one {α : Type*} {M : Type*} [CommMonoid M]
    (g : α → M) : ∀ (L : List α) (a : α), L.Nodup → a ∈ L →
      (∀ b ∈ L, b ≠ a → g b = 1) → (L.map g).prod = g a := by
  intro L
  induction L with
  | nil =>
      intro a _ ha _
      simp at ha
  | cons b L ih =>
      intro a hnd ha house_one_le_one_house_function_and_theta_polynomials
      rw [List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp ha with h | h
      · have hL : (L.map g).prod = 1 := by
          refine list_map_prod_eq_one_of_all_one g L ?_
          intro c hc
          refine house_one_le_one_house_function_and_theta_polynomials c (List.mem_cons.mpr (Or.inr hc)) ?_
          intro hca
          exact absurd (show b ∈ L by rw [← h, ← hca]; exact hc) (List.nodup_cons.mp hnd).1
        rw [hL, mul_one, h]
      · have hb : g b = 1 := by
          refine house_one_le_one_house_function_and_theta_polynomials b (List.mem_cons.mpr (Or.inl rfl)) ?_
          intro hba
          exact absurd (show b ∈ L by rw [hba]; exact h) (List.nodup_cons.mp hnd).1
        rw [hb, one_mul]
        exact ih a (List.nodup_cons.mp hnd).2 h
          (fun c hc => house_one_le_one_house_function_and_theta_polynomials c (List.mem_cons.mpr (Or.inr hc)))

theorem ideal_sheaf_val_at_point_pow [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) {D : X.IdealSheafData}
    (hD : is_effectively_cartier_divisor p D) {C : Set X} (hC : maximal_irreducible_in_support D C) {x : X}
    (hx : x ∈ C) :
    stalk_ideal (intersection_of_twisted_vanishing_ideals I D) x = stalk_ideal D x ^ ideal_sheaf_order_at_irreducible I hC.isIrreducible := by
  classical
  have h_irred_comp_iff : ∀ C' : Set X, C' ∈ irreducible_components_finset D ↔ maximal_irreducible_in_support D C' := by
    intro C'
    simp only [irreducible_components_finset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hCS : C ∈ irreducible_components_finset D := (h_irred_comp_iff C).mpr hC
  have stalk_ideal_vanishes : stalk_ideal (twisted_vanishing_ideal I D C) x
      = stalk_ideal D x ^ ideal_sheaf_order_at_irreducible I hC.isIrreducible :=
    twisted_vanishing_ideal_stalk_at_point_in_C p I hD hC hx
  refine le_antisymm ?_ ?_
  · have h1 : intersection_of_twisted_vanishing_ideals I D ≤ twisted_vanishing_ideal I D C := by
      rw [intersection_of_twisted_vanishing_ideals_unfold]
      exact Finset.inf_le hCS
    have h2 := stalk_ideal_monotone h1 x
    rwa [stalk_ideal_vanishes] at h2
  · have hle : ((irreducible_components_finset D).toList.map (fun C' => twisted_vanishing_ideal I D C')).prod
        ≤ intersection_of_twisted_vanishing_ideals I D := by
      rw [intersection_of_twisted_vanishing_ideals_unfold]
      refine Finset.le_inf ?_
      intro C' hC'
      exact list_prod_le_each_member _ (twisted_vanishing_ideal I D C')
        (List.mem_map.mpr ⟨C', Finset.mem_toList.mpr hC', rfl⟩)
    have H_product_rule : stalk_ideal
        ((irreducible_components_finset D).toList.map (fun C' => twisted_vanishing_ideal I D C')).prod x
        = stalk_ideal (twisted_vanishing_ideal I D C) x := by
      rw [ideal_sheaf_data_prod_eval, List.map_map]
      refine prod_map_eq_single_when_others_one (fun C' => stalk_ideal (twisted_vanishing_ideal I D C') x)
        ((irreducible_components_finset D).toList) C (Finset.nodup_toList _)
        (Finset.mem_toList.mpr hCS) ?_
      intro C' hC' kernel_nonzero
      show stalk_ideal (twisted_vanishing_ideal I D C') x = 1
      have h_maximal_irred : maximal_irreducible_in_support D C' := (h_irred_comp_iff C').mp (Finset.mem_toList.mp hC')
      have hdisj : Disjoint C C' := hC.disjoint_divisor_support h_maximal_irred p hD (Ne.symm kernel_nonzero)
      have h_c_prime : x ∉ C' := Set.disjoint_left.mp hdisj hx
      rw [twisted_vanishing_ideal_outside_support I D C' h_c_prime, Ideal.one_eq_top]
    have h3 := stalk_ideal_monotone hle x
    rw [H_product_rule, stalk_ideal_vanishes] at h3
    exact h3

def prod_intersection_with [TopologicalSpace.NoetherianSpace ↥X] (E : List X.IdealSheafData)
    (I : X.IdealSheafData) : X.IdealSheafData :=
  (E.map (fun D => intersection_of_twisted_vanishing_ideals I D)).prod

theorem prod_intersection_with_unfold [TopologicalSpace.NoetherianSpace ↥X] (E : List X.IdealSheafData)
    (I : X.IdealSheafData) :
    prod_intersection_with E I = (E.map (fun D => intersection_of_twisted_vanishing_ideals I D)).prod := rfl

theorem valuation_of_prod_intersection_with [TopologicalSpace.NoetherianSpace ↥X]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) (x : X) :
    stalk_ideal (prod_intersection_with E I) x =
      (E.map (fun D => stalk_ideal (intersection_of_twisted_vanishing_ideals I D) x)).prod := by
  have h : prod_intersection_with E I = (E.map (fun D => intersection_of_twisted_vanishing_ideals I D)).prod := rfl
  rw [h, ideal_sheaf_data_prod_eval, List.map_map]
  rfl

private theorem ideal_mul_commutes_with_eval (I J : X.IdealSheafData) (W : X.affineOpens) :
    (I * J).ideal W = I.ideal W * J.ideal W := rfl

private theorem ideal_top_is_top (W : X.affineOpens) :
    (⊤ : X.IdealSheafData).ideal W = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr (by simp)

private theorem ideal_one_is_one (W : X.affineOpens) :
    (1 : X.IdealSheafData).ideal W = 1 := by
  rw [Ideal.one_eq_top]
  exact ideal_top_is_top W

private theorem ideal_pow_commutes_with_eval (J : X.IdealSheafData) (n : ℕ)
    (W : X.affineOpens) : (J ^ n).ideal W = J.ideal W ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ideal_one_is_one W
  | succ n ih => rw [pow_succ, pow_succ, ideal_mul_commutes_with_eval, ih]

private theorem ideal_list_prod_commutes_with_eval (L : List X.IdealSheafData) (W : X.affineOpens) :
    L.prod.ideal W = (L.map (fun J => J.ideal W)).prod := by
  induction L with
  | nil => rw [List.prod_nil, List.map_nil, List.prod_nil]; exact ideal_one_is_one W
  | cons J L ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons, ideal_mul_commutes_with_eval, ih]

private theorem vanishing_ideal_outside_support_is_top (C : Set X) (h_is_closed_9 : IsClosed C) (W : X.affineOpens)
    (h : ∀ y : X, y ∈ (W : X.Opens) → y ∉ C) :
    (Scheme.IdealSheafData.vanishingIdeal
      (⟨C, h_is_closed_9⟩ : TopologicalSpace.Closeds ↥X)).ideal W = ⊤ := by
  refine (Ideal.eq_top_iff_one _).mpr ?_
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
  intro q hq
  have h_smooth_bound : (W.2.fromSpec).base q ∈ C := hq
  have h_in_hyp : (W.2.fromSpec).base q ∈ ((W : X.Opens) : Set ↥X) := by
    rw [← AlgebraicGeometry.IsAffineOpen.range_fromSpec W.2]
    exact Set.mem_range_self q
  have hmem : (W.2.fromSpec).base q ∈ (W : X.Opens) := h_in_hyp
  exact absurd h_smooth_bound (h _ hmem)

private theorem ideal_sheaf_diff_outside_support_is_top (I D : X.IdealSheafData) (C : Set X)
    (W : X.affineOpens) (h : ∀ y : X, y ∈ (W : X.Opens) → y ∉ C) :
    (twisted_vanishing_ideal I D C).ideal W = ⊤ := by
  by_cases hC : maximal_irreducible_in_support D C
  · rw [twisted_vanishing_ideal_of_irreducible I D hC, ideal_pow_commutes_with_eval,
      vanishing_ideal_outside_support_is_top C hC.is_closed_step_in_domain W h, ← Ideal.one_eq_top, one_pow]
  · rw [twisted_vanishing_ideal_of_not_irreducible I D hC]
    exact ideal_top_is_top W

private theorem exists_nonzero_divisor_generating_intersection [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I D : X.IdealSheafData)
    (hD : is_effectively_cartier_divisor p D) (x : X) :
    ∃ Ω : X.Opens, x ∈ Ω ∧ ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
      ∃ g ∈ nonZeroDivisors Γ(X, (W : X.Opens)),
        (intersection_of_twisted_vanishing_ideals I D).ideal W = Ideal.span {g} := by
  classical
  have h_irred_comp_iff : ∀ C' : Set X, C' ∈ irreducible_components_finset D ↔ maximal_irreducible_in_support D C' := by
    intro C'
    simp only [irreducible_components_finset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have h_tower_growth : ∀ W : X.affineOpens,
      (((irreducible_components_finset D).toList.map (fun C => twisted_vanishing_ideal I D C)).prod).ideal W
        ≤ (intersection_of_twisted_vanishing_ideals I D).ideal W := by
    intro W
    have hle : ((irreducible_components_finset D).toList.map (fun C => twisted_vanishing_ideal I D C)).prod
        ≤ intersection_of_twisted_vanishing_ideals I D := by
      rw [intersection_of_twisted_vanishing_ideals_unfold]
      refine Finset.le_inf ?_
      intro C' hC'
      exact list_prod_le_each_member _ (twisted_vanishing_ideal I D C')
        (List.mem_map.mpr ⟨C', Finset.mem_toList.mpr hC', rfl⟩)
    exact hle W
  by_cases hx : ∃ C ∈ irreducible_components_finset D, x ∈ C
  · obtain ⟨C₀, h_c0_bound, h_witness_c⟩ := hx
    have hC₀ : maximal_irreducible_in_support D C₀ := (h_irred_comp_iff C₀).mp h_c0_bound
    obtain ⟨V, hV, hxV, n, c, j, h_ideal_restrict_eq, cayley_transform_result, -, h_log_height_bound_14, -⟩ :=
      hC₀.local_structure_at_point_in_distinguished_set p hD x h_witness_c
    refine ⟨V, hxV, ?_⟩
    intro W hWV
    refine ⟨(c.restrict_embedding_to_smaller_subalgebra hWV).mv_polynomial_var_image j ^ ideal_sheaf_order_at_irreducible I hC₀.isIrreducible,
      pow_mem (covering_nonzero_divisors W.2 (c.restrict_embedding_to_smaller_subalgebra hWV) j) _, ?_⟩
    have hres : ideal_sheaf_data_restrict D (W : X.Opens) = (c.restrict_embedding_to_smaller_subalgebra hWV).pullback_ideal {j} :=
      section_restriction_compat hWV c D {j} h_ideal_restrict_eq
    have h_bound_14 : D.ideal W = Ideal.span {(c.restrict_embedding_to_smaller_subalgebra hWV).mv_polynomial_var_image j} := by
      have h1 := tale_chart_data.ideal_sheaf_data_span (c.restrict_embedding_to_smaller_subalgebra hWV) W.2 D {j} hres
      simpa using h1
    have h_standard_smooth_2 : (twisted_vanishing_ideal I D C₀).ideal W
        = Ideal.span {(c.restrict_embedding_to_smaller_subalgebra hWV).mv_polynomial_var_image j ^ ideal_sheaf_order_at_irreducible I hC₀.isIrreducible} := by
      rw [twisted_vanishing_ideal_of_irreducible I D hC₀, ideal_pow_commutes_with_eval,
        h_log_height_bound_14 W hWV, h_bound_14, Ideal.span_singleton_pow]
    have pointwise_eq_hyp : ∀ C : Set X, C ∈ (irreducible_components_finset D).toList → C ≠ C₀ →
        (twisted_vanishing_ideal I D C).ideal W = ⊤ := by
      intro C h_image_in_r kernel_nonzero
      have h_max_irred : maximal_irreducible_in_support D C := (h_irred_comp_iff C).mp (Finset.mem_toList.mp h_image_in_r)
      refine ideal_sheaf_diff_outside_support_is_top I D C W ?_
      intro y hy h_c_exists_3
      have hyV : y ∈ V := hWV hy
      have h_approx_growth : y ∈ (D.support : Set X) := h_max_irred.h_subset_support h_c_exists_3
      have h_mem_c0 : y ∈ C₀ := cayley_transform_result y hyV h_approx_growth
      have hdisj : Disjoint C C₀ := h_max_irred.disjoint_divisor_support hC₀ p hD kernel_nonzero
      exact (Set.disjoint_left.mp hdisj h_c_exists_3) h_mem_c0
    have h_irreducible_list : (((irreducible_components_finset D).toList.map
        (fun C => twisted_vanishing_ideal I D C)).prod).ideal W = (twisted_vanishing_ideal I D C₀).ideal W := by
      rw [ideal_list_prod_commutes_with_eval, List.map_map]
      refine prod_map_eq_single_when_others_one (fun C => (twisted_vanishing_ideal I D C).ideal W)
        ((irreducible_components_finset D).toList) C₀ (Finset.nodup_toList _)
        (Finset.mem_toList.mpr h_c0_bound) ?_
      intro C' hC' kernel_nonzero
      show (twisted_vanishing_ideal I D C').ideal W = 1
      rw [Ideal.one_eq_top]
      exact pointwise_eq_hyp C' hC' kernel_nonzero
    refine le_antisymm ?_ ?_
    · rw [← h_standard_smooth_2]
      have hle : intersection_of_twisted_vanishing_ideals I D ≤ twisted_vanishing_ideal I D C₀ := by
        rw [intersection_of_twisted_vanishing_ideals_unfold]
        exact Finset.inf_le h_c0_bound
      exact hle W
    · rw [← h_standard_smooth_2, ← h_irreducible_list]
      exact h_tower_growth W
  · push Not at hx
    have hclosed : IsClosed (⋃ C ∈ (irreducible_components_finset D : Set (Set X)), C) := by
      refine Set.Finite.isClosed_biUnion (irreducible_components_finset D).finite_toSet ?_
      intro C hC
      exact ((h_irred_comp_iff C).mp (Finset.mem_coe.mp hC)).is_closed_step_in_domain
    refine ⟨⟨(⋃ C ∈ (irreducible_components_finset D : Set (Set X)), C)ᶜ, hclosed.isOpen_compl⟩, ?_, ?_⟩
    · intro hmem
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨C, hC, hxC⟩ := hmem
      exact hx C (Finset.mem_coe.mp hC) hxC
    · intro W hw_2
      refine ⟨1, one_mem _, ?_⟩
      rw [Ideal.span_singleton_one]
      have cubic_diophantine_bound_for_helper_fn : ∀ C ∈ (irreducible_components_finset D).toList,
          (twisted_vanishing_ideal I D C).ideal W = 1 := by
        intro C hC
        rw [Ideal.one_eq_top]
        refine ideal_sheaf_diff_outside_support_is_top I D C W ?_
        intro y hy h_c_exists_3
        have hyS : y ∈ (⋃ C' ∈ (irreducible_components_finset D : Set (Set X)), C') :=
          Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_toList.mp hC)) h_c_exists_3
        exact absurd hyS (hw_2 hy)
      have irred_components_map : (((irreducible_components_finset D).toList.map
          (fun C => twisted_vanishing_ideal I D C)).prod).ideal W = ⊤ := by
        rw [ideal_list_prod_commutes_with_eval, List.map_map, ← Ideal.one_eq_top]
        exact list_map_prod_eq_one_of_all_one (fun C => (twisted_vanishing_ideal I D C).ideal W)
          ((irreducible_components_finset D).toList) cubic_diophantine_bound_for_helper_fn
      refine le_antisymm le_top ?_
      rw [← irred_components_map]
      exact h_tower_growth W

private theorem exists_nonzero_divisor_generating_list_prod_intersection [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (x : X) :
    ∀ L : List X.IdealSheafData, (∀ D ∈ L, is_effectively_cartier_divisor p D) →
      ∃ Ω : X.Opens, x ∈ Ω ∧ ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
        ∃ g ∈ nonZeroDivisors Γ(X, (W : X.Opens)),
          ((L.map (fun D => intersection_of_twisted_vanishing_ideals I D)).prod).ideal W = Ideal.span {g} := by
  intro L
  induction L with
  | nil =>
      intro _
      refine ⟨⊤, trivial, ?_⟩
      intro W _
      refine ⟨1, one_mem _, ?_⟩
      rw [List.map_nil, List.prod_nil, Ideal.span_singleton_one]
      exact ideal_top_is_top W
  | cons D L ih =>
      intro hmem
      obtain ⟨Ω₁, h_omega_one, h₁⟩ := exists_nonzero_divisor_generating_intersection p I D
        (hmem D (List.mem_cons.mpr (Or.inl rfl))) x
      obtain ⟨Ω₂, h_omega_exists, h₂⟩ := ih (fun D' hD' => hmem D' (List.mem_cons.mpr (Or.inr hD')))
      refine ⟨Ω₁ ⊓ Ω₂, ⟨h_omega_one, h_omega_exists⟩, ?_⟩
      intro W hW
      obtain ⟨g₁, hg₁, he₁⟩ := h₁ W (le_trans hW inf_le_left)
      obtain ⟨g₂, hg₂, he₂⟩ := h₂ W (le_trans hW inf_le_right)
      refine ⟨g₁ * g₂, mul_mem hg₁ hg₂, ?_⟩
      rw [List.map_cons, List.prod_cons, ideal_mul_commutes_with_eval, he₁, he₂,
        Ideal.span_singleton_mul_span_singleton]

theorem prod_intersection_with_satisfies_condition [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (I : X.IdealSheafData)
    (hE : tale_covering_condition p E) : locally_principal_ideal (prod_intersection_with E I) := by
  intro x
  obtain ⟨Ω, h_sub_eq, sym_implies⟩ := exists_nonzero_divisor_generating_list_prod_intersection p I x E
    (fun D hD => member_implies_effectively_cartier p E hE D hD)
  obtain ⟨U, hxU⟩ := Scheme.exists_affine_open_containing_point_v2 x
  have hU : IsAffineOpen (U : X.Opens) := U.2
  obtain ⟨f, h_deriv_ne, hxf⟩ := hU.exists_basicOpen_le (⟨x, h_sub_eq⟩ : ↥Ω) hxU
  obtain ⟨g, hg, h_estimate_2⟩ := sym_implies (X.affineBasicOpen f) h_deriv_ne
  refine ⟨X.affineBasicOpen f, g, hxf, hg, ?_⟩
  rw [prod_intersection_with_unfold]
  exact h_estimate_2

private theorem nat_cast_succ_le_of_not_le (n : ℕ) (b : ℕ∞) (h : ¬ b ≤ (n : ℕ∞)) :
    ((n + 1 : ℕ) : ℕ∞) ≤ b := by
  rw [Nat.cast_succ]
  exact ENat.natCast_add_one_le_iff.2 (not_le.mp h)

private theorem list_map_prod_eq_single_nonunit {α : Type*} {M : Type*} [CommMonoid M] (g : α → M) :
    ∀ (L : List α) (i : ℕ) (hi : i < L.length),
      (∀ (j : ℕ) (hj : j < L.length), j ≠ i → g L[j] = 1) → (L.map g).prod = g L[i] := by
  intro L
  induction L with
  | nil =>
      intro i hi
      exact absurd hi (by simp only [List.length_nil]; omega)
  | cons b L ih =>
      intro i hi house_one_le_one_house_function_and_theta_polynomials
      cases i with
      | zero =>
          have h1 : (L.map g).prod = 1 := by
            refine list_map_prod_eq_one_of_all_one g L ?_
            intro y hy
            obtain ⟨j, hj, h_im_le_flatness⟩ := List.getElem_of_mem hy
            have h2 := house_one_le_one_house_function_and_theta_polynomials (j + 1) (by simp only [List.length_cons]; omega) (by omega)
            rw [← h_im_le_flatness]
            simpa using h2
          show (List.map g (b :: L)).prod = g b
          rw [List.map_cons, List.prod_cons, h1, mul_one]
      | succ i =>
          have hi' : i < L.length := by
            simp only [List.length_cons] at hi
            omega
          have hb : g b = 1 := by
            have h0 := house_one_le_one_house_function_and_theta_polynomials 0 (by simp only [List.length_cons]; omega) (by omega)
            simpa using h0
          have h_prod_bound : (L.map g).prod = g L[i] := by
            refine ih i hi' ?_
            intro j hj hji
            have h2 := house_one_le_one_house_function_and_theta_polynomials (j + 1) (by simp only [List.length_cons]; omega) (by omega)
            simpa using h2
          show (List.map g (b :: L)).prod = g L[i]
          rw [List.map_cons, List.prod_cons, hb, one_mul]
          exact h_prod_bound

private theorem distinct_sections_cannot_share_maximal_ideal (p : X ⟶ Spec (CommRingCat.of k))
    {V : X.Opens} (hV : IsAffineOpen V) {m : ℕ} (c : tale_chart_data p V m)
    {D D' : X.IdealSheafData} {t s : Fin m} (height_one_spectrum_of_maximal : t ≠ s)
    (h_ideal_restrict_eq : ideal_sheaf_data_restrict D V = c.pullback_ideal {t})
    (ideal_sheaf_restrict_eq_2 : ideal_sheaf_data_restrict D' V = c.pullback_ideal {s})
    {x : ↥X} (hx : x ∈ V)
    (hmax : stalk_ideal D x = IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    (x_in_support : x ∈ D'.support) : False := by
  classical
  have h_c_in_span : stalk_ideal D x =
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image t)} : Set (X.presheaf.stalk x)) :=
    stalk_ideal_from_affine_cover_generator p hV c t D h_ideal_restrict_eq x hx
  have h_stalk_ideal_eq_5 : stalk_ideal D' x =
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image s)} : Set (X.presheaf.stalk x)) :=
    stalk_ideal_from_affine_cover_generator p hV c s D' ideal_sheaf_restrict_eq_2 x hx
  have hle : stalk_ideal D' x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (mem_support_iff_stalk_le_maximal_ideal D' x).mp x_in_support
  have hmem : (X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image s) ∈ stalk_ideal D x := by
    rw [hmax]
    refine hle ?_
    rw [h_stalk_ideal_eq_5]
    exact Ideal.mem_span_singleton_self _
  rw [h_c_in_span, Ideal.mem_span_singleton'] at hmem
  obtain ⟨g, hg⟩ := hmem
  let : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
  have h_prime_compl : IsLocalization (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := hV.isLocalization_stalk ⟨x, hx⟩
  have halg : (algebraMap Γ(X, V) (X.presheaf.stalk x)) = (X.presheaf.germ V x hx).hom := rfl
  obtain ⟨w, hw⟩ := IsLocalization.surj
    (M := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) g
  have hw' : g * (X.presheaf.germ V x hx).hom (w.2 : Γ(X, V))
      = (X.presheaf.germ V x hx).hom w.1 := by
    rw [← halg]
    exact hw
  have heq : (algebraMap Γ(X, V) (X.presheaf.stalk x)) ((w.2 : Γ(X, V)) * c.mv_polynomial_var_image s)
      = (algebraMap Γ(X, V) (X.presheaf.stalk x)) (w.1 * c.mv_polynomial_var_image t) := by
    rw [map_mul, map_mul, halg, ← hg, ← hw']
    ring
  obtain ⟨v, frame_derivative_formula⟩ : ∃ v : (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl,
      (v : Γ(X, V)) * ((w.2 : Γ(X, V)) * c.mv_polynomial_var_image s)
        = (v : Γ(X, V)) * (w.1 * c.mv_polynomial_var_image t) :=
    (IsLocalization.eq_iff_exists (M := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
      (S := X.presheaf.stalk x)).mp heq
  have h_deformation : ((v : Γ(X, V)) * (w.2 : Γ(X, V))) ∈ Ideal.span ({c.mv_polynomial_var_image t} : Set Γ(X, V)) := by
    refine covering_X_j_absorbs_X_s_times_x hV c height_one_spectrum_of_maximal ((v : Γ(X, V)) * (w.2 : Γ(X, V))) ?_
    have hmul : c.mv_polynomial_var_image s * ((v : Γ(X, V)) * (w.2 : Γ(X, V)))
        = ((v : Γ(X, V)) * w.1) * c.mv_polynomial_var_image t := by linear_combination frame_derivative_formula
    rw [hmul]
    exact Ideal.mem_span_singleton'.mpr ⟨(v : Γ(X, V)) * w.1, rfl⟩
  have hunit : IsUnit ((X.presheaf.germ V x hx).hom ((v : Γ(X, V)) * (w.2 : Γ(X, V)))) := by
    rw [← halg, map_mul]
    exact (IsLocalization.map_units (X.presheaf.stalk x) v).mul
      (IsLocalization.map_units (X.presheaf.stalk x) w.2)
  have hfin : (X.presheaf.germ V x hx).hom ((v : Γ(X, V)) * (w.2 : Γ(X, V)))
      ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    rw [← hmax, h_c_in_span]
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp h_deformation
    refine Ideal.mem_span_singleton'.mpr ⟨(X.presheaf.germ V x hx).hom z, ?_⟩
    rw [← map_mul, hz]
  exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hfin)) hunit

private theorem multiplicity_at_generic_point_of_product [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (I : X.IdealSheafData)
    (hE : tale_covering_condition p E) {D : X.IdealSheafData} (hD : D ∈ E) {C : Set X}
    (hC : maximal_irreducible_in_support D C) :
    stalk_ideal (prod_intersection_with E I) hC.isIrreducible.genericPoint =
      stalk_ideal D hC.isIrreducible.genericPoint ^ ideal_sheaf_order_at_irreducible I hC.isIrreducible := by
  classical
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, h_mem_proof⟩ := List.getElem_of_mem hD
  have hloc : is_effectively_cartier_divisor p D := member_implies_effectively_cartier p E hE D hD
  obtain ⟨-, hpos⟩ := (tale_covering_condition_iff p E).mp hE
  obtain ⟨U, hu_nonzero, m, c, a, hinj, hnone, hsome⟩ :=
    locally_split_by_chart.elim_2 (hpos hC.isIrreducible.genericPoint)
  have h_stalk_ideal : stalk_ideal D hC.isIrreducible.genericPoint
      = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    order_at_generic_point_is_maximal_ideal p D hloc hC.isIrreducible hC.h_subset_support hC.maximal
  have generic_point_support : hC.isIrreducible.genericPoint ∈ D.support := hC.generic_point_in_support
  obtain ⟨t, hat⟩ : ∃ t : Fin m, a i0 = some t := by
    cases hai : a i0 with
    | none =>
        refine absurd generic_point_support (support_avoid_open_with_trivial_ideal D U ?_ _ hu_nonzero)
        rw [← h_mem_proof]
        exact hnone i0 kernel_preservation_bounded_height_polynomials_and_eigenform_exi hai
    | some t =>
        refine ⟨t, ?_⟩
        simp
  have h_mul_le_12 : ideal_sheaf_data_restrict D U = c.pullback_ideal {t} := by
    rw [← h_mem_proof]
    exact hsome i0 kernel_preservation_bounded_height_polynomials_and_eigenform_exi t hat
  have pointwise_eq_hyp : ∀ (j : ℕ) (hj : j < E.length), j ≠ i0 →
      hC.isIrreducible.genericPoint ∉ (E[j].support : Set ↥X) := by
    intro j hj h_membership hmem
    cases haj : a j with
    | none =>
        exact support_avoid_open_with_trivial_ideal E[j] U (hnone j hj haj) _ hu_nonzero hmem
    | some s =>
        have height_one_spectrum_of_maximal : t ≠ s := by
          intro h
          exact h_membership (hinj j hj i0 kernel_preservation_bounded_height_polynomials_and_eigenform_exi t (by rw [haj, h]) hat)
        have tau_maps_into_o : hC.isIrreducible.genericPoint ∈ E[j].support := hmem
        have h_in_closure : hC.isIrreducible.genericPoint ∈ (⨆ W : X.affineOpens, (W : X.Opens)) := by
          rw [AlgebraicGeometry.iSup_affineOpens_eq_top X]
          trivial
        obtain ⟨W, h_eta_in_w⟩ := TopologicalSpace.Opens.mem_iSup.mp h_in_closure
        obtain ⟨f, hfU, eventually_eq_f⟩ :=
          W.2.exists_basicOpen_le (⟨hC.isIrreducible.genericPoint, hu_nonzero⟩ : ↥U) h_eta_in_w
        have h_basic_open_mem : hC.isIrreducible.genericPoint ∈ X.basicOpen f := eventually_eq_f
        have h_affine_open_4 : IsAffineOpen (X.basicOpen f) := W.2.basicOpen f
        exact distinct_sections_cannot_share_maximal_ideal p h_affine_open_4 (c.restrict_embedding_to_smaller_subalgebra hfU) height_one_spectrum_of_maximal
          (section_restriction_compat hfU c D {t} h_mul_le_12)
          (section_restriction_compat hfU c E[j] {s} (hsome j hj s haj))
          h_basic_open_mem h_stalk_ideal tau_maps_into_o
  have H_product_rule : (E.map (fun D' => stalk_ideal (intersection_of_twisted_vanishing_ideals I D') hC.isIrreducible.genericPoint)).prod
      = stalk_ideal (intersection_of_twisted_vanishing_ideals I E[i0]) hC.isIrreducible.genericPoint := by
    refine list_map_prod_eq_single_nonunit
      (fun D' => stalk_ideal (intersection_of_twisted_vanishing_ideals I D') hC.isIrreducible.genericPoint) E i0 kernel_preservation_bounded_height_polynomials_and_eigenform_exi ?_
    intro j hj h_membership
    show stalk_ideal (intersection_of_twisted_vanishing_ideals I E[j]) hC.isIrreducible.genericPoint = 1
    have h1 : stalk_ideal (intersection_of_twisted_vanishing_ideals I E[j]) hC.isIrreducible.genericPoint = ⊤ :=
      intersection_twisted_vanishing_outside_support I E[j] (pointwise_eq_hyp j hj h_membership)
    rw [h1, Ideal.one_eq_top]
  rw [valuation_of_prod_intersection_with, H_product_rule, h_mem_proof,
    ideal_sheaf_val_at_point_pow p I hloc hC hC.generic_point_in_nonempty_open]

theorem relative_multiplicity_of_product [TopologicalSpace.NoetherianSpace ↥X]
    [IsLocallyNoetherian X] (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) (hE : tale_covering_condition p E)
    (hI : gen_generic_preservation I) {D : X.IdealSheafData} (hD : D ∈ E) {C : Set X}
    (hC : maximal_irreducible_in_support D C) :
    ideal_sheaf_order (prod_intersection_with E I) hC.isIrreducible.genericPoint =
      (ideal_sheaf_order_at_irreducible I hC.isIrreducible : ℕ∞) := by
  classical
  have hloc : is_effectively_cartier_divisor p D := member_implies_effectively_cartier p E hE D hD
  have h_stalk_ideal : stalk_ideal D hC.isIrreducible.genericPoint
      = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    order_at_generic_point_is_maximal_ideal p D hloc hC.isIrreducible hC.h_subset_support hC.maximal
  have h_stalk_ideal_eq : stalk_ideal (prod_intersection_with E I) hC.isIrreducible.genericPoint
      = stalk_ideal D hC.isIrreducible.genericPoint ^ ideal_sheaf_order_at_irreducible I hC.isIrreducible :=
    multiplicity_at_generic_point_of_product p E I hE hD hC
  have hmono : stalk_ideal (prod_intersection_with E I) hC.isIrreducible.genericPoint
      = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
        ^ ideal_sheaf_order_at_irreducible I hC.isIrreducible := by
    rw [h_stalk_ideal_eq, h_stalk_ideal]
  have h_ideal_sheaf_4 : ideal_sheaf_order I hC.isIrreducible.genericPoint
      = ((ideal_sheaf_order_at_irreducible I hC.isIrreducible : ℕ) : ℕ∞) :=
    (irreducible_dim_eq_generic_point_dim hC hI).symm
  have h3 : stalk_ideal I hC.isIrreducible.genericPoint
      ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
        ^ ideal_sheaf_order_at_irreducible I hC.isIrreducible := by
    rw [← h_stalk_ideal]
    exact ideal_sheaf_order_bound p D hloc hC.isIrreducible
      hC.h_subset_support hC.maximal I (ideal_sheaf_order_at_irreducible I hC.isIrreducible)
      (le_of_eq h_ideal_sheaf_4.symm) hC.isIrreducible.genericPoint hC.generic_point_in_nonempty_open
  refine le_antisymm ?_ ((le_ideal_sheaf_order_iff_pow_le_stalk _ _ _).mpr (le_of_eq hmono))
  by_contra hcon
  have h2 : ((ideal_sheaf_order_at_irreducible I hC.isIrreducible + 1 : ℕ) : ℕ∞)
      ≤ ideal_sheaf_order (prod_intersection_with E I) hC.isIrreducible.genericPoint :=
    nat_cast_succ_le_of_not_le (ideal_sheaf_order_at_irreducible I hC.isIrreducible) _ hcon
  rw [le_ideal_sheaf_order_iff_pow_le_stalk, hmono] at h2
  exact order_not_bounded_by_power p D hloc hC.isIrreducible hC.h_subset_support
    hC.maximal I (ideal_sheaf_order_at_irreducible I hC.isIrreducible) h_ideal_sheaf_4
    (by rw [h_stalk_ideal]; exact le_trans h3 h2)

def ideal_sheaf_complement [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) : X.IdealSheafData :=
  ideal_sheaf_colon I (prod_intersection_with E I)

theorem ideal_sheaf_complement_unfold [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) :
    ideal_sheaf_complement E I = ideal_sheaf_colon I (prod_intersection_with E I) := rfl

private theorem principal_ideal_prod_membership {R : Type*} [CommRing R] {α : Type*}
    (F : α → Ideal R) :
    ∀ (L : List α) (g : ℕ → R),
      (∀ (i : ℕ) (h : i < L.length), F L[i] = Ideal.span ({g i} : Set R)) →
      (∀ (i : ℕ), i < L.length → ∀ (j : ℕ), j < L.length → i ≠ j →
        ∀ (n : ℕ) (w : R), g j * w ∈ Ideal.span ({g i ^ n} : Set R) →
          w ∈ Ideal.span ({g i ^ n} : Set R)) →
      ∀ z : R, (∀ (i : ℕ), i < L.length → z ∈ Ideal.span ({g i} : Set R)) →
        z ∈ (L.map F).prod := by
  intro L
  induction L with
  | nil =>
      intro g _ _ z _
      rw [List.map_nil, List.prod_nil, Ideal.one_eq_top]
      exact Submodule.mem_top
  | cons b L ih =>
      intro g hF hcan z hz
      have corollary_Q : F b = Ideal.span ({g 0} : Set R) := by
        have h := hF 0 (by simp only [List.length_cons]; omega)
        simpa using h
      have norm_nonneg_z : z ∈ Ideal.span ({g 0} : Set R) :=
        hz 0 (by simp only [List.length_cons]; omega)
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp norm_nonneg_z
      have hzy : z = g 0 * y := by rw [← hy]; ring
      have w_inductive_hyp : y ∈ (L.map F).prod := by
        refine ih (fun i => g (i + 1)) ?_ ?_ y ?_
        · intro i h
          have h2 := hF (i + 1) (by simp only [List.length_cons]; omega)
          simpa using h2
        · intro i hi j hj hij n w hw
          exact hcan (i + 1) (by simp only [List.length_cons]; omega) (j + 1)
            (by simp only [List.length_cons]; omega) (by omega) n w hw
        · intro i h
          have hzi : z ∈ Ideal.span ({g (i + 1)} : Set R) :=
            hz (i + 1) (by simp only [List.length_cons]; omega)
          have h_mem_span : g 0 * y ∈ Ideal.span ({g (i + 1) ^ 1} : Set R) := by
            rw [pow_one, ← hzy]
            exact hzi
          have h3 := hcan (i + 1) (by simp only [List.length_cons]; omega) 0
            (by simp only [List.length_cons]; omega) (by omega) 1 y h_mem_span
          rwa [pow_one] at h3
      have hg0 : g 0 ∈ F b := by
        rw [corollary_Q]
        exact Ideal.mem_span_singleton_self _
      rw [List.map_cons, List.prod_cons, hzy]
      exact Ideal.mul_mem_mul hg0 w_inductive_hyp

private theorem localization_cancellation {S : Type*} [CommRing S] {q : Submonoid S}
    {A : Type*} [CommRing A] [Algebra S A] [IsLocalization q A] (b d : S)
    (hcan : ∀ w : S, b * w ∈ Ideal.span ({d} : Set S) → w ∈ Ideal.span ({d} : Set S))
    (z : A) (hz : algebraMap S A b * z ∈ Ideal.span ({algebraMap S A d} : Set A)) :
    z ∈ Ideal.span ({algebraMap S A d} : Set A) := by
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨⟨z₀, w₁⟩, hz₁⟩ := IsLocalization.surj (M := q) (S := A) z
  obtain ⟨⟨u₀, w₂⟩, hu₁⟩ := IsLocalization.surj (M := q) (S := A) u
  have key : algebraMap S A (b * z₀ * (w₂ : S)) = algebraMap S A (d * u₀ * (w₁ : S)) := by
    simp only [map_mul]
    linear_combination (-(algebraMap S A b) * algebraMap S A (w₂ : S)) * hz₁ +
      (algebraMap S A d * algebraMap S A (w₁ : S)) * hu₁ +
      (-(algebraMap S A (w₁ : S)) * algebraMap S A (w₂ : S)) * hu
  obtain ⟨cc, hcc⟩ := (IsLocalization.eq_iff_exists (M := q) (S := A)).mp key
  have hmem : b * (z₀ * (w₂ : S) * (cc : S)) ∈ Ideal.span ({d} : Set S) :=
    Ideal.mem_span_singleton'.mpr ⟨u₀ * (w₁ : S) * (cc : S), by linear_combination -hcc⟩
  obtain ⟨v, frame_derivative_formula⟩ := Ideal.mem_span_singleton'.mp (hcan _ hmem)
  have reduce_polynomial_identity_to_S : z * algebraMap S A ((w₁ : S) * (w₂ : S) * (cc : S)) ∈
      Ideal.span ({algebraMap S A d} : Set A) := by
    refine Ideal.mem_span_singleton'.mpr ⟨algebraMap S A v, ?_⟩
    have reduction_coordinate_height_dichotomy : algebraMap S A (z₀ * (w₂ : S) * (cc : S)) = algebraMap S A (v * d) := by rw [frame_derivative_formula]
    simp only [map_mul] at reduction_coordinate_height_dichotomy ⊢
    linear_combination -reduction_coordinate_height_dichotomy - (algebraMap S A (w₂ : S) * algebraMap S A (cc : S)) * hz₁
  have hunit : IsUnit (algebraMap S A ((w₁ : S) * (w₂ : S) * (cc : S))) := by
    have h1 := IsLocalization.map_units (M := q) (S := A) w₁
    have h2 := IsLocalization.map_units (M := q) (S := A) w₂
    have h3 := IsLocalization.map_units (M := q) (S := A) cc
    rw [map_mul, map_mul]
    exact (h1.mul h2).mul h3
  obtain ⟨exists_derivative_operator, h_u_distinct⟩ := hunit
  have h7 := (Ideal.span ({algebraMap S A d} : Set A)).mul_mem_right ((exists_derivative_operator⁻¹ : Aˣ) : A) reduce_polynomial_identity_to_S
  rw [mul_assoc, ← h_u_distinct, Units.mul_inv, mul_one] at h7
  exact h7

private theorem stalk_coprime_cancellation (p : X ⟶ Spec (CommRingCat.of k))
    {V : X.Opens} (hV : IsAffineOpen V) {m : ℕ} (c : tale_chart_data p V m) {x : X} (hx : x ∈ V)
    {i j : Fin m} (hij : i ≠ j) (N : ℕ) (z : X.presheaf.stalk x)
    (hz : (X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image j) * z ∈
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image i) ^ N} : Set (X.presheaf.stalk x))) :
    z ∈ Ideal.span ({(X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image i) ^ N} :
      Set (X.presheaf.stalk x)) := by
  let : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
  have : IsLocalization (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.presheaf.stalk x) :=
    hV.isLocalization_stalk ⟨x, hx⟩
  have is_unit_preserved_under_ring_map : ∀ y : Γ(X, V), algebraMap Γ(X, V) (X.presheaf.stalk x) y =
      (X.presheaf.germ V x hx).hom y := fun _ => rfl
  have house_pow_le_pow_house : algebraMap Γ(X, V) (X.presheaf.stalk x) (c.mv_polynomial_var_image i ^ N) =
      (X.presheaf.germ V x hx).hom (c.mv_polynomial_var_image i) ^ N := by
    rw [map_pow, is_unit_preserved_under_ring_map]
  have log_bound_2 := localization_cancellation
    (q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) (c.mv_polynomial_var_image j) (c.mv_polynomial_var_image i ^ N)
    (fun w hw => covering_X_j_pow_absorbs_X_s_times_x hV c hij N w hw) z
    (by rw [house_pow_le_pow_house, is_unit_preserved_under_ring_map]; exact hz)
  rwa [house_pow_le_pow_house] at log_bound_2

theorem ideal_sheaf_factorization [TopologicalSpace.NoetherianSpace ↥X]
    [IsLocallyNoetherian X] (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) (hE : tale_covering_condition p E) :
    prod_intersection_with E I * ideal_sheaf_complement E I = I := by
  have hM : locally_principal_ideal (prod_intersection_with E I) :=
    prod_intersection_with_satisfies_condition p E I hE
  have hIM : I ≤ prod_intersection_with E I := by
    rw [ideal_sheaf_le_iff_pointwise]
    intro x
    obtain ⟨-, h_covering_4⟩ := (tale_covering_condition_iff p E).mp hE
    obtain ⟨U, hxU, m, c, twisted_section, hinj, hnone, hsome⟩ := locally_split_by_chart.elim_2 (h_covering_4 x)
    obtain ⟨V, h_affine_open_4, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hxU
    have h_condition_5 : ∀ i : ℕ, ∃ partial_diag_product : X.presheaf.stalk x, ∀ h : i < E.length,
        stalk_ideal (intersection_of_twisted_vanishing_ideals I (E[i]'h)) x = Ideal.span ({partial_diag_product} : Set (X.presheaf.stalk x)) ∧
        stalk_ideal I x ≤ Ideal.span ({partial_diag_product} : Set (X.presheaf.stalk x)) ∧
        (partial_diag_product = 1 ∨ ∃ (t : Fin m) (tower_function_growth_tower_construction : ℕ), twisted_section i = some t ∧
          partial_diag_product = (X.presheaf.germ V x hxV).hom ((c.restrict_embedding_to_smaller_subalgebra hVU).mv_polynomial_var_image t) ^ tower_function_growth_tower_construction) := by
      intro i
      by_cases hi : i < E.length
      · by_cases hxs : x ∈ (((E[i]'hi)).support : Set ↥X)
        · have eff_cartier_div : is_effectively_cartier_divisor p (E[i]'hi) :=
            member_implies_effectively_cartier p E hE (E[i]'hi) (List.getElem_mem hi)
          obtain ⟨C, hC, hxC⟩ := exists_open_covering_set_at_point (E[i]'hi) x hxs
          have h_alg_independent_2 : ∃ t : Fin m, twisted_section i = some t := by
            by_contra hcon
            push Not at hcon
            have h_twisted_none : twisted_section i = none := by
              cases hca : twisted_section i with
              | none => rfl
              | some t => exact absurd hca (hcon t)
            exact absurd hxs (support_avoid_open_with_trivial_ideal (E[i]'hi) U
              (hnone i hi h_twisted_none) x hxU)
          obtain ⟨t, h_idempotent_6⟩ := h_alg_independent_2
          have h_mul_le_12 : ideal_sheaf_data_restrict (E[i]'hi) U = c.pullback_ideal {t} := hsome i hi t h_idempotent_6
          have h_ideal_restrict_eq : ideal_sheaf_data_restrict (E[i]'hi) V = (c.restrict_embedding_to_smaller_subalgebra hVU).pullback_ideal {t} :=
            section_restriction_compat hVU c (E[i]'hi) {t} h_mul_le_12
          have hst : stalk_ideal (E[i]'hi) x =
              Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.restrict_embedding_to_smaller_subalgebra hVU).mv_polynomial_var_image t)} :
                Set (X.presheaf.stalk x)) :=
            stalk_ideal_from_affine_cover_generator p h_affine_open_4 (c.restrict_embedding_to_smaller_subalgebra hVU) t (E[i]'hi) h_ideal_restrict_eq x hxV
          have hA : stalk_ideal (intersection_of_twisted_vanishing_ideals I (E[i]'hi)) x =
              Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.restrict_embedding_to_smaller_subalgebra hVU).mv_polynomial_var_image t) ^
                ideal_sheaf_order_at_irreducible I hC.isIrreducible} : Set (X.presheaf.stalk x)) := by
            rw [ideal_sheaf_val_at_point_pow p I eff_cartier_div hC hxC, hst, Ideal.span_singleton_pow]
          have hB : stalk_ideal I x ≤
              Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.restrict_embedding_to_smaller_subalgebra hVU).mv_polynomial_var_image t) ^
                ideal_sheaf_order_at_irreducible I hC.isIrreducible} : Set (X.presheaf.stalk x)) := by
            have hn : ((ideal_sheaf_order_at_irreducible I hC.isIrreducible : ℕ) : ℕ∞) ≤
                ideal_sheaf_order I hC.isIrreducible.genericPoint := by
              rw [ideal_sheaf_order_at_irreducible_unfold]
              exact ENat.natCast_toNat_le_self _
            have hle := ideal_sheaf_order_bound p (E[i]'hi) eff_cartier_div
              hC.isIrreducible hC.h_subset_support hC.maximal I
              (ideal_sheaf_order_at_irreducible I hC.isIrreducible) hn x hxC
            rwa [hst, Ideal.span_singleton_pow] at hle
          exact ⟨(X.presheaf.germ V x hxV).hom ((c.restrict_embedding_to_smaller_subalgebra hVU).mv_polynomial_var_image t) ^
            ideal_sheaf_order_at_irreducible I hC.isIrreducible,
            fun _ => ⟨hA, hB, Or.inr ⟨t, ideal_sheaf_order_at_irreducible I hC.isIrreducible, h_idempotent_6, rfl⟩⟩⟩
        · have hA : stalk_ideal (intersection_of_twisted_vanishing_ideals I (E[i]'hi)) x =
              Ideal.span ({1} : Set (X.presheaf.stalk x)) := by
            rw [intersection_twisted_vanishing_outside_support I (E[i]'hi) hxs,
              Ideal.span_singleton_one]
          have hB : stalk_ideal I x ≤ Ideal.span ({1} : Set (X.presheaf.stalk x)) := by
            rw [Ideal.span_singleton_one]
            exact le_top
          exact ⟨1, fun _ => ⟨hA, hB, Or.inl rfl⟩⟩
      · exact ⟨1, fun h => absurd h hi⟩
    choose partial_diag_product hee using h_condition_5
    have hcan : ∀ (i : ℕ), i < E.length → ∀ (j : ℕ), j < E.length → i ≠ j →
        ∀ (n : ℕ) (w : X.presheaf.stalk x),
          partial_diag_product j * w ∈ Ideal.span ({partial_diag_product i ^ n} : Set (X.presheaf.stalk x)) →
            w ∈ Ideal.span ({partial_diag_product i ^ n} : Set (X.presheaf.stalk x)) := by
      intro i hi j hj hij n w hw
      rcases (hee i hi).2.2 with hi1 | ⟨sc_inv_lam_pow_c, bi, hai, explicit_5x5_matrix⟩
      · rw [hi1, one_pow, Ideal.span_singleton_one]
        exact Submodule.mem_top
      · rcases (hee j hj).2.2 with hj1 | ⟨coordinate_growth_bound, commutator_maps_B_to_L, haj, h_e_s_in_j⟩
        · rw [hj1, one_mul] at hw
          exact hw
        · have htne : sc_inv_lam_pow_c ≠ coordinate_growth_bound := by
            intro h_norm_sq_nonneg
            refine hij ?_
            have h_twisted_section : twisted_section j = some sc_inv_lam_pow_c := by rw [h_norm_sq_nonneg]; exact haj
            exact hinj i hi j hj sc_inv_lam_pow_c hai h_twisted_section
          have sieve_exists : ∀ (N : ℕ) (off_diagonal_block : X.presheaf.stalk x),
              (X.presheaf.germ V x hxV).hom ((c.restrict_embedding_to_smaller_subalgebra hVU).mv_polynomial_var_image coordinate_growth_bound) * off_diagonal_block ∈
                Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.restrict_embedding_to_smaller_subalgebra hVU).mv_polynomial_var_image sc_inv_lam_pow_c) ^ N} :
                  Set (X.presheaf.stalk x)) →
              off_diagonal_block ∈ Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.restrict_embedding_to_smaller_subalgebra hVU).mv_polynomial_var_image sc_inv_lam_pow_c) ^ N} :
                  Set (X.presheaf.stalk x)) :=
            fun N off_diagonal_block z_decomposition =>
              stalk_coprime_cancellation p h_affine_open_4 (c.restrict_embedding_to_smaller_subalgebra hVU) hxV htne N off_diagonal_block z_decomposition
          rw [explicit_5x5_matrix, h_e_s_in_j] at hw
          rw [explicit_5x5_matrix]
          rw [← pow_mul] at hw ⊢
          exact pow_mem_span_implies_mem_span _ _ sieve_exists (bi * n) commutator_maps_B_to_L w hw
    rw [valuation_of_prod_intersection_with]
    intro z hz
    refine principal_ideal_prod_membership (fun D => stalk_ideal (intersection_of_twisted_vanishing_ideals I D) x) E partial_diag_product ?_
      hcan z ?_
    · intro i h
      exact (hee i h).1
    · intro i h
      exact (hee i h).2.1 hz
  rw [ideal_sheaf_complement_unfold]
  exact hM.locally_principal_colon_mul_eq hIM

private theorem ideal_sheaf_comap_local_description (Ω : X.Opens)
    (V : Ω.toScheme.affineOpens) :
    ∃ (W : X.affineOpens) (e : (V : Ω.toScheme.Opens) ≤
        (TopologicalSpace.Opens.map Ω.ι.base).obj (W : X.Opens)),
      (W : X.Opens) ≤ Ω ∧ ∀ A : X.IdealSheafData,
        (A.comap Ω.ι).ideal V
          = Ideal.map (Ω.ι.appLE (W : X.Opens) (V : Ω.toScheme.Opens) e).hom (A.ideal W) := by
  have normalized_ratio_eq_p : IsAffineOpen (Ω.ι ''ᵁ (V : Ω.toScheme.Opens)) :=
    V.2.image_of_isOpenImmersion Ω.ι
  have he : (V : Ω.toScheme.Opens) ≤
      (TopologicalSpace.Opens.map Ω.ι.base).obj (Ω.ι ''ᵁ (V : Ω.toScheme.Opens)) := by
    intro y hy
    exact ⟨y, hy, rfl⟩
  have hle : (Ω.ι ''ᵁ (V : Ω.toScheme.Opens)) ≤ Ω := by
    rintro z ⟨y, -, rfl⟩
    exact y.2
  exact ⟨⟨_, normalized_ratio_eq_p⟩, he, hle, fun A =>
    Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict A Ω.ι ⟨_, normalized_ratio_eq_p⟩ V he⟩

private theorem ideal_sheaf_comap_extensionality (A B : X.IdealSheafData) (Ω : X.Opens)
    (h : ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω → A.ideal W = B.ideal W) :
    A.comap Ω.ι = B.comap Ω.ι := by
  refine le_antisymm ?_ ?_
  · intro V
    obtain ⟨W, e, hW, group_convolution_form⟩ := ideal_sheaf_comap_local_description Ω V
    rw [group_convolution_form A, group_convolution_form B, h W hW]
  · intro V
    obtain ⟨W, e, hW, group_convolution_form⟩ := ideal_sheaf_comap_local_description Ω V
    rw [group_convolution_form A, group_convolution_form B, h W hW]

private theorem ideal_sheaf_comap_one (Ω : X.Opens) :
    (1 : X.IdealSheafData).comap Ω.ι = 1 := by
  rw [Scheme.IdealSheafData.one_eq_top]
  exact Scheme.IdealSheafData.comap_top _

private theorem ideal_sheaf_comap_prod (Ω : X.Opens) :
    ∀ (n : ℕ) (J : Fin n → X.IdealSheafData),
      (∏ i, J i).comap Ω.ι = ∏ i, (J i).comap Ω.ι := by
  intro n
  induction n with
  | zero =>
      intro J
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact ideal_sheaf_comap_one Ω
  | succ n ih =>
      intro J
      rw [Fin.prod_univ_succ, Scheme.IdealSheafData.comap_mul, ih (fun i => J i.succ),
        Fin.prod_univ_succ]

private theorem local_power_agreement_of_ideal_sheaf [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I D : X.IdealSheafData)
    (hD : is_effectively_cartier_divisor p D) (x : X) :
    ∃ Ω : X.Opens, x ∈ Ω ∧ ∃ a : ℕ, ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
      (intersection_of_twisted_vanishing_ideals I D).ideal W = (D ^ a).ideal W := by
  classical
  have h_irred_comp_iff : ∀ C' : Set X, C' ∈ irreducible_components_finset D ↔ maximal_irreducible_in_support D C' := by
    intro C'
    simp only [irreducible_components_finset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have h_tower_growth : ∀ W : X.affineOpens,
      (((irreducible_components_finset D).toList.map (fun C => twisted_vanishing_ideal I D C)).prod).ideal W
        ≤ (intersection_of_twisted_vanishing_ideals I D).ideal W := by
    intro W
    have hle : ((irreducible_components_finset D).toList.map (fun C => twisted_vanishing_ideal I D C)).prod
        ≤ intersection_of_twisted_vanishing_ideals I D := by
      rw [intersection_of_twisted_vanishing_ideals_unfold]
      refine Finset.le_inf ?_
      intro C' hC'
      exact list_prod_le_each_member _ (twisted_vanishing_ideal I D C')
        (List.mem_map.mpr ⟨C', Finset.mem_toList.mpr hC', rfl⟩)
    exact hle W
  by_cases hx : ∃ C ∈ irreducible_components_finset D, x ∈ C
  · obtain ⟨C₀, h_c0_bound, h_witness_c⟩ := hx
    have hC₀ : maximal_irreducible_in_support D C₀ := (h_irred_comp_iff C₀).mp h_c0_bound
    obtain ⟨V, hV, hxV, n, c, j, h_ideal_restrict_eq, cayley_transform_result, -, h_log_height_bound_14, -⟩ :=
      hC₀.local_structure_at_point_in_distinguished_set p hD x h_witness_c
    refine ⟨V, hxV, ideal_sheaf_order_at_irreducible I hC₀.isIrreducible, ?_⟩
    intro W hWV
    have hres : ideal_sheaf_data_restrict D (W : X.Opens) = (c.restrict_embedding_to_smaller_subalgebra hWV).pullback_ideal {j} :=
      section_restriction_compat hWV c D {j} h_ideal_restrict_eq
    have h_bound_14 : D.ideal W = Ideal.span {(c.restrict_embedding_to_smaller_subalgebra hWV).mv_polynomial_var_image j} := by
      have h1 := tale_chart_data.ideal_sheaf_data_span (c.restrict_embedding_to_smaller_subalgebra hWV) W.2 D {j} hres
      simpa using h1
    have h_standard_smooth_2 : (twisted_vanishing_ideal I D C₀).ideal W
        = Ideal.span {(c.restrict_embedding_to_smaller_subalgebra hWV).mv_polynomial_var_image j ^ ideal_sheaf_order_at_irreducible I hC₀.isIrreducible} := by
      rw [twisted_vanishing_ideal_of_irreducible I D hC₀, ideal_pow_commutes_with_eval,
        h_log_height_bound_14 W hWV, h_bound_14, Ideal.span_singleton_pow]
    have ideal_divisibility : (D ^ ideal_sheaf_order_at_irreducible I hC₀.isIrreducible).ideal W
        = Ideal.span {(c.restrict_embedding_to_smaller_subalgebra hWV).mv_polynomial_var_image j ^ ideal_sheaf_order_at_irreducible I hC₀.isIrreducible} := by
      rw [ideal_pow_commutes_with_eval, h_bound_14, Ideal.span_singleton_pow]
    have pointwise_eq_hyp : ∀ C : Set X, C ∈ (irreducible_components_finset D).toList → C ≠ C₀ →
        (twisted_vanishing_ideal I D C).ideal W = ⊤ := by
      intro C h_image_in_r kernel_nonzero
      have h_max_irred : maximal_irreducible_in_support D C := (h_irred_comp_iff C).mp (Finset.mem_toList.mp h_image_in_r)
      refine ideal_sheaf_diff_outside_support_is_top I D C W ?_
      intro y hy h_c_exists_3
      have hyV : y ∈ V := hWV hy
      have h_approx_growth : y ∈ (D.support : Set X) := h_max_irred.h_subset_support h_c_exists_3
      have h_mem_c0 : y ∈ C₀ := cayley_transform_result y hyV h_approx_growth
      have hdisj : Disjoint C C₀ := h_max_irred.disjoint_divisor_support hC₀ p hD kernel_nonzero
      exact (Set.disjoint_left.mp hdisj h_c_exists_3) h_mem_c0
    have h_irreducible_list : (((irreducible_components_finset D).toList.map
        (fun C => twisted_vanishing_ideal I D C)).prod).ideal W = (twisted_vanishing_ideal I D C₀).ideal W := by
      rw [ideal_list_prod_commutes_with_eval, List.map_map]
      refine prod_map_eq_single_when_others_one (fun C => (twisted_vanishing_ideal I D C).ideal W)
        ((irreducible_components_finset D).toList) C₀ (Finset.nodup_toList _)
        (Finset.mem_toList.mpr h_c0_bound) ?_
      intro C' hC' kernel_nonzero
      show (twisted_vanishing_ideal I D C').ideal W = 1
      rw [Ideal.one_eq_top]
      exact pointwise_eq_hyp C' hC' kernel_nonzero
    rw [ideal_divisibility, ← h_standard_smooth_2]
    refine le_antisymm ?_ ?_
    · have hle : intersection_of_twisted_vanishing_ideals I D ≤ twisted_vanishing_ideal I D C₀ := by
        rw [intersection_of_twisted_vanishing_ideals_unfold]
        exact Finset.inf_le h_c0_bound
      exact hle W
    · rw [← h_irreducible_list]
      exact h_tower_growth W
  · push Not at hx
    have hclosed : IsClosed (⋃ C ∈ (irreducible_components_finset D : Set (Set X)), C) := by
      refine Set.Finite.isClosed_biUnion (irreducible_components_finset D).finite_toSet ?_
      intro C hC
      exact ((h_irred_comp_iff C).mp (Finset.mem_coe.mp hC)).is_closed_step_in_domain
    refine ⟨⟨(⋃ C ∈ (irreducible_components_finset D : Set (Set X)), C)ᶜ, hclosed.isOpen_compl⟩,
      ?_, 0, ?_⟩
    · intro hmem
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨C, hC, hxC⟩ := hmem
      exact hx C (Finset.mem_coe.mp hC) hxC
    · intro W hw_2
      rw [pow_zero, ideal_one_is_one, Ideal.one_eq_top]
      have cubic_diophantine_bound_for_helper_fn : ∀ C ∈ (irreducible_components_finset D).toList,
          (twisted_vanishing_ideal I D C).ideal W = 1 := by
        intro C hC
        rw [Ideal.one_eq_top]
        refine ideal_sheaf_diff_outside_support_is_top I D C W ?_
        intro y hy h_c_exists_3
        have hyS : y ∈ (⋃ C' ∈ (irreducible_components_finset D : Set (Set X)), C') :=
          Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_toList.mp hC)) h_c_exists_3
        exact absurd hyS (hw_2 hy)
      have irred_components_map : (((irreducible_components_finset D).toList.map
          (fun C => twisted_vanishing_ideal I D C)).prod).ideal W = ⊤ := by
        rw [ideal_list_prod_commutes_with_eval, List.map_map, ← Ideal.one_eq_top]
        exact list_map_prod_eq_one_of_all_one (fun C => (twisted_vanishing_ideal I D C).ideal W)
          ((irreducible_components_finset D).toList) cubic_diophantine_bound_for_helper_fn
      refine le_antisymm le_top ?_
      rw [← irred_components_map]
      exact h_tower_growth W

private theorem local_power_agreement_of_product_ideal_sheaf
    [TopologicalSpace.NoetherianSpace ↥X] (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (x : X) :
    ∀ (n : ℕ) (g : Fin n → X.IdealSheafData), (∀ i, is_effectively_cartier_divisor p (g i)) →
      ∃ Ω : X.Opens, x ∈ Ω ∧ ∃ a : Fin n → ℕ, ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
        ((List.ofFn fun i => intersection_of_twisted_vanishing_ideals I (g i)).prod).ideal W = (∏ i, g i ^ a i).ideal W := by
  intro n
  induction n with
  | zero =>
      intro g _
      refine ⟨⊤, trivial, Fin.elim0, ?_⟩
      intro W _
      simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih =>
      intro g hg
      obtain ⟨Ω₁, h_omega_one, a₀, h₁⟩ := local_power_agreement_of_ideal_sheaf p I (g 0) (hg 0) x
      obtain ⟨Ω₂, h_omega_exists, a', h₂⟩ := ih (fun i => g i.succ) (fun i => hg i.succ)
      refine ⟨Ω₁ ⊓ Ω₂, ⟨h_omega_one, h_omega_exists⟩, Fin.cons a₀ a', ?_⟩
      intro W hW
      have e1 := h₁ W (le_trans hW inf_le_left)
      have e2 := h₂ W (le_trans hW inf_le_right)
      simp only [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
      rw [ideal_mul_commutes_with_eval, ideal_mul_commutes_with_eval, e1, e2]
      simp only [Fin.cons_zero, Fin.cons_succ]

theorem smooth_quotient_ideal_existence [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (E : List X.IdealSheafData)
    (hE : tale_covering_condition p E) (I : X.IdealSheafData) (hI : gen_generic_preservation I) :
    ∃ M N : X.IdealSheafData, factorization_with_support_condition E I M N := by
  classical
  have h_find_spec_3 : ∀ i : Fin E.length, is_effectively_cartier_divisor p (E.get i) := by
    intro i
    refine member_implies_effectively_cartier p E hE _ ?_
    simp
  refine ⟨prod_intersection_with E I, ideal_sheaf_complement E I, ?_, ?_, ?_, ?_⟩
  · exact (ideal_sheaf_factorization p E I hE).symm
  · intro z hz
    by_contra hcon
    have hnot : ∀ D ∈ E, z ∉ (D.support : Set X) := by
      intro D hD hmem
      refine hcon ?_
      rw [Set.mem_iUnion₂]
      exact ⟨D, hD, hmem⟩
    have htop : stalk_ideal (prod_intersection_with E I) z = ⊤ := by
      rw [valuation_of_prod_intersection_with, ← Ideal.one_eq_top]
      refine list_map_prod_eq_one_of_all_one (fun D => stalk_ideal (intersection_of_twisted_vanishing_ideals I D) z) E ?_
      intro D hD
      rw [intersection_twisted_vanishing_outside_support I D (hnot D hD), Ideal.one_eq_top]
    have hz' : z ∈ (prod_intersection_with E I).support := hz
    exact (mem_support_iff_stalk_ne_top (prod_intersection_with E I) z).mp hz' htop
  · intro x
    obtain ⟨Ω, h_sub_eq, a, ha⟩ :=
      local_power_agreement_of_product_ideal_sheaf p I x E.length E.get h_find_spec_3
    refine ⟨Ω, h_sub_eq, a, ?_⟩
    have hlist : (List.ofFn fun i : Fin E.length => intersection_of_twisted_vanishing_ideals I (E.get i))
        = E.map fun D => intersection_of_twisted_vanishing_ideals I D := by
      refine List.ext_getElem (by simp) ?_
      intro i h1 h2
      simp
    have jacobian_eq : (prod_intersection_with E I).comap Ω.ι
        = (∏ i : Fin E.length, E.get i ^ a i).comap Ω.ι := by
      refine ideal_sheaf_comap_extensionality _ _ Ω ?_
      intro W hW
      have hW' := ha W hW
      rw [hlist] at hW'
      rw [prod_intersection_with_unfold]
      exact hW'
    rw [jacobian_eq, ideal_sheaf_comap_prod Ω E.length (fun i => E.get i ^ a i)]
    exact Finset.prod_congr rfl
      (fun i _ => Scheme.IdealSheafData.comap_pow (E.get i) Ω.ι (a i))
  · intro D hD C irreducible_map h_c_subset_support weight_bound_2 h_c0_le_n
    have hC : maximal_irreducible_in_support D C :=
      { isIrreducible := irreducible_map
        maximal := fun C' h1 h2 h3 => Set.Subset.antisymm (weight_bound_2 C' h1 h3 h2) h2
        h_subset_support := h_c_subset_support }
    have hloc : is_effectively_cartier_divisor p D := member_implies_effectively_cartier p E hE D hD
    have h_stalk_ideal : stalk_ideal D hC.isIrreducible.genericPoint
        = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
      order_at_generic_point_is_maximal_ideal p D hloc hC.isIrreducible hC.h_subset_support
        hC.maximal
    have stalk_ideal_mem : stalk_ideal (prod_intersection_with E I) hC.isIrreducible.genericPoint
        = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
          ^ ideal_sheaf_order_at_irreducible I hC.isIrreducible := by
      rw [multiplicity_at_generic_point_of_product p E I hE hD hC, h_stalk_ideal]
    have hN : stalk_ideal (ideal_sheaf_complement E I) hC.isIrreducible.genericPoint
        ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
      (mem_support_iff_stalk_le_maximal_ideal _ _).mp (h_c0_le_n hC.generic_point_in_nonempty_open)
    have eq_maximal_ideal : stalk_ideal I hC.isIrreducible.genericPoint
        = stalk_ideal (prod_intersection_with E I) hC.isIrreducible.genericPoint
          * stalk_ideal (ideal_sheaf_complement E I) hC.isIrreducible.genericPoint := by
      rw [← stalk_map_mul, ideal_sheaf_factorization p E I hE]
    have hle : stalk_ideal I hC.isIrreducible.genericPoint
        ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
          ^ (ideal_sheaf_order_at_irreducible I hC.isIrreducible + 1) := by
      rw [eq_maximal_ideal, stalk_ideal_mem, pow_succ]
      exact Ideal.mul_mono le_rfl hN
    have h2 : ((ideal_sheaf_order_at_irreducible I hC.isIrreducible + 1 : ℕ) : ℕ∞)
        ≤ ideal_sheaf_order I hC.isIrreducible.genericPoint :=
      (le_ideal_sheaf_order_iff_pow_le_stalk I _ _).mpr hle
    rw [← irreducible_dim_eq_generic_point_dim hC hI] at h2
    have h3 : ideal_sheaf_order_at_irreducible I hC.isIrreducible + 1
        ≤ ideal_sheaf_order_at_irreducible I hC.isIrreducible := by exact_mod_cast h2
    omega

end ideal_sheaf_smooth_resolution

end
