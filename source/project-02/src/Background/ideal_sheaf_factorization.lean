import Mathlib
import Background.blowup_factorization
import Background.ideal_sheaf_operations
import Background.ideal_sheaf_localization_4
import Background.scheme_ideal_sheaf_support
import Background.ideal_sheaf_localization_3
import Background.stalk_ideal_germ
import Background.smooth_ideal_order
import Background.ideal_sheaf_comap_stalk
import Background.affine_open_neighborhoods
import Background.prime_ideal_intersection
import Background.cartier_divisor_ideal_sheaf
import Background.monomial_ideal_sheaf
import Background.normalized_blowup_sequence

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

variable {X : Scheme.{u}}

theorem ideal_sheaf_stalk_power_from_exponent [IsLocallyNoetherian X]
    (M : X.IdealSheafData) (η : X) (a : ℕ)
    (hM : stalk_ideal M η = IsLocalRing.maximalIdeal ↥(X.presheaf.stalk η) ^ a)
    (hfin : ideal_sheaf_order M η ≠ ⊤) :
    ideal_sheaf_order M η = (a : ℕ∞) := by
  have h_noetherian_adjoin : IsNoetherianRing (X.presheaf.stalk η) := inferInstance
  have hbot : stalk_ideal M η ≠ ⊥ := fun h => hfin ((multiplicity_eq_top_iff_stalk_eq_bot M η).mpr h)
  have hle : (a : ℕ∞) ≤ ideal_sheaf_order M η := (le_ideal_sheaf_order_iff_pow_le_stalk M η a).mpr (le_of_eq hM)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  have h_ideal_sheaf_order_5 : ideal_sheaf_order M η = (n : ℕ∞) := hn.symm
  have han : a ≤ n := by
    rw [h_ideal_sheaf_order_5] at hle
    exact_mod_cast hle
  have hna : n ≤ a := by
    by_contra hc
    push Not at hc
    have hc' : a + 1 ≤ n := by omega
    have h1 : ((a + 1 : ℕ) : ℕ∞) ≤ ideal_sheaf_order M η := by
      rw [h_ideal_sheaf_order_5]
      exact_mod_cast hc'
    have h2 : stalk_ideal M η ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ (a + 1) :=
      (le_ideal_sheaf_order_iff_pow_le_stalk M η (a + 1)).mp h1
    have hps : IsLocalRing.maximalIdeal (X.presheaf.stalk η) •
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a)
        = IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ (a + 1) := by
      rw [Ideal.smul_eq_mul, pow_succ, mul_comm]
    have aeval_homogeneous_scaling_span_integrality_transcendence : (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a) ≤
        IsLocalRing.maximalIdeal (X.presheaf.stalk η) •
          (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a) := by
      rw [hps, ← hM]
      exact h2
    have hz : (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η))
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η) ^ a)
        (IsNoetherian.noetherian _) aeval_homogeneous_scaling_span_integrality_transcendence
        (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    exact hbot (by rw [hM, hz])
  rw [h_ideal_sheaf_order_5]
  exact_mod_cast le_antisymm hna han

def ideal_sheaf_product_factorization (E : List X.IdealSheafData) (M : X.IdealSheafData) (U : X.Opens)
    (a : Fin E.length → ℕ) : Prop :=
  ideal_sheaf_data_restrict M U =
    ((List.finRange E.length).map (fun j => ideal_sheaf_data_restrict (E.get j) U ^ a j)).prod

theorem ideal_sheaf_product_factorization_iff (E : List X.IdealSheafData) (M : X.IdealSheafData) (U : X.Opens)
    (a : Fin E.length → ℕ) :
    ideal_sheaf_product_factorization E M U a ↔
      ideal_sheaf_data_restrict M U =
        ((List.finRange E.length).map (fun j => ideal_sheaf_data_restrict (E.get j) U ^ a j)).prod :=
  Iff.rfl

private theorem ideal_map_commutes_with_list_prod {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (L : List (Ideal R)) :
    Ideal.map f L.prod = (L.map (fun I => Ideal.map f I)).prod :=
  map_list_prod (Ideal.mapHom f) L

private theorem ideal_eq_of_map_eq_retraction {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g : S →+* R) (hgf : ∀ z, g (f z) = z) {A B : Ideal R}
    (hAB : Ideal.map f A = Ideal.map f B) : A = B := by
  have hcomp : g.comp f = RingHom.id R := RingHom.ext hgf
  have hA : Ideal.map g (Ideal.map f A) = A := by rw [Ideal.map_map, hcomp, Ideal.map_id]
  have hB : Ideal.map g (Ideal.map f B) = B := by rw [Ideal.map_map, hcomp, Ideal.map_id]
  rw [← hA, ← hB, hAB]

private theorem comm_ring_cat_comp_apply {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (k : A ⟶ C) (hk : f ≫ g = k) (z : A) : g.hom (f.hom z) = k.hom z := by
  rw [← hk, CommRingCat.hom_comp]
  rfl

private theorem comm_ring_cat_iso_inv_apply {A B : CommRingCat.{u}} (f : A ⟶ B) [IsIso f]
    (z : A) : (inv f).hom (f.hom z) = z := by
  rw [comm_ring_cat_comp_apply f (inv f) (𝟙 A) (IsIso.hom_inv_id f) z, CommRingCat.hom_id]
  rfl

theorem ideal_sheaf_stalk_product_factorization (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (U : X.Opens) (a : Fin E.length → ℕ) (h : ideal_sheaf_product_factorization E M U a) (x : X) (hx : x ∈ U) :
    stalk_ideal M x =
      ((List.finRange E.length).map (fun j => stalk_ideal (E.get j) x ^ a j)).prod := by
  have h' : ideal_sheaf_data_restrict M U
      = ((List.finRange E.length).map (fun j => ideal_sheaf_data_restrict (E.get j) U ^ a j)).prod := h
  have hxr : x ∈ Set.range (⇑U.ι.base) := by
    rw [Scheme.Opens.range_ι]
    exact hx
  obtain ⟨y, hy⟩ := hxr
  subst hy
  have hgf : ∀ z, (inv (U.ι.stalkMap y)).hom ((U.ι.stalkMap y).hom z) = z :=
    fun z => comm_ring_cat_iso_inv_apply (U.ι.stalkMap y) z
  refine ideal_eq_of_map_eq_retraction (U.ι.stalkMap y).hom (inv (U.ι.stalkMap y)).hom hgf ?_
  have hL : ((List.finRange E.length).map
        (fun j => stalk_ideal (E.get j) (U.ι.base y) ^ a j)).map
        (fun I => Ideal.map (U.ι.stalkMap y).hom I)
      = ((List.finRange E.length).map (fun j => ideal_sheaf_data_restrict (E.get j) U ^ a j)).map
        (fun I => stalk_ideal I y) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left ?_
    intro j _
    show Ideal.map (U.ι.stalkMap y).hom (stalk_ideal (E.get j) (U.ι.base y) ^ a j)
        = stalk_ideal (ideal_sheaf_data_restrict (E.get j) U ^ a j) y
    rw [stalk_map_pow, ideal_sheaf_data_restrict_eq_comap, ideal_sheaf_comap_stalk_eq, Ideal.map_pow]
  rw [ideal_map_commutes_with_list_prod, hL, ← ideal_sheaf_data_prod_eval, ← h', ideal_sheaf_data_restrict_eq_comap,
    ideal_sheaf_comap_stalk_eq]

theorem smooth_split_ideal_sheaf_order_equal {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (h_covering_10 : tale_covering_condition p E) {I M N : X.IdealSheafData}
    (_hI : gen_generic_preservation I) (hsplit : factorization_with_support_condition E I M N)
    {D : X.IdealSheafData} (hD : D ∈ E) {C : Set X} (hC : maximal_irreducible_in_support D C) :
    ideal_sheaf_order M hC.isIrreducible.genericPoint = ideal_sheaf_order I hC.isIrreducible.genericPoint := by
  have h_log_product_bound : ∀ C' : Set X, IsIrreducible C' → C' ⊆ (D.support : Set X) → C ⊆ C' → C' ⊆ C := by
    intro C' h1 h2 h3
    have he := hC.maximal C' h1 h3 h2
    intro y hy
    rw [he] at hy
    exact hy
  have h_n_ne_zero_2 : ¬ C ⊆ (N.support : Set X) :=
    hsplit.h_support_condition D hD C hC.isIrreducible hC.h_subset_support h_log_product_bound
  have h_size_component : hC.isIrreducible.genericPoint ∉ N.support := by
    intro h
    refine h_n_ne_zero_2 ?_
    rw [← hC.maximal_irreducible_is_closure_of_generic]
    exact (N.support.2).closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h)
  have h0 : ideal_sheaf_order N hC.isIrreducible.genericPoint = 0 :=
    (multiplicity_zero_iff_not_support N hC.isIrreducible.genericPoint).mpr h_size_component
  rw [hsplit.eq_mul, order_function_additive k p M N hC.isIrreducible.genericPoint, h0, add_zero]

theorem smooth_split_exponent_bound {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (h_covering_10 : tale_covering_condition p E) {I M N : X.IdealSheafData}
    (hI : gen_generic_preservation I) (hsplit : factorization_with_support_condition E I M N)
    (U : X.Opens) (a : Fin E.length → ℕ) (ha : ideal_sheaf_product_factorization E M U a)
    (l : Fin E.length) {C' : Set X} (hC' : maximal_irreducible_in_support (E.get l) C')
    (x : X) (hxU : x ∈ U) (hxC : x ∈ C') :
    a l ≤ ideal_sheaf_order_at_irreducible I hC'.isIrreducible := by
  have h_contain : x ∈ closure ({hC'.isIrreducible.genericPoint} : Set X) := by
    rw [hC'.maximal_irreducible_is_closure_of_generic]
    exact hxC
  have hu_nonzero : hC'.isIrreducible.genericPoint ∈ U := by
    obtain ⟨z, h_mem_u, hz⟩ := mem_closure_iff.mp h_contain (U : Set X) U.isOpen hxU
    rw [Set.mem_singleton_iff] at hz
    rw [← hz]
    exact h_mem_u
  have H_product_rule : stalk_ideal M hC'.isIrreducible.genericPoint =
      ((List.finRange E.length).map
        (fun j => stalk_ideal (E.get j) hC'.isIrreducible.genericPoint ^ a j)).prod :=
    ideal_sheaf_stalk_product_factorization E M U a ha hC'.isIrreducible.genericPoint hu_nonzero
  have hlen : (l : ℕ) <
      ((List.finRange E.length).map
        (fun j => stalk_ideal (E.get j) hC'.isIrreducible.genericPoint ^ a j)).length := by
    simp
  have exists_index_x : ((List.finRange E.length).map
        (fun j => stalk_ideal (E.get j) hC'.isIrreducible.genericPoint ^ a j))[(l : ℕ)]'hlen
      = stalk_ideal (E.get l) hC'.isIrreducible.genericPoint ^ a l := by
    simp
  have h1 : stalk_ideal M hC'.isIrreducible.genericPoint ≤
      stalk_ideal (E.get l) hC'.isIrreducible.genericPoint ^ a l := by
    rw [H_product_rule, ← exists_index_x]
    exact Ideal.list_prod_le_nth_entry _ _ hlen
  have hle : stalk_ideal (E.get l) hC'.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC'.isIrreducible.genericPoint) :=
    (mem_support_iff_stalk_le_maximal_ideal (E.get l)
      hC'.isIrreducible.genericPoint).mp hC'.generic_point_in_support
  have h2 : (a l : ℕ∞) ≤ ideal_sheaf_order M hC'.isIrreducible.genericPoint :=
    (le_ideal_sheaf_order_iff_pow_le_stalk M hC'.isIrreducible.genericPoint (a l)).mpr
      (h1.trans (Ideal.pow_right_mono hle (a l)))
  have hIM : I ≤ M := by
    rw [hsplit.eq_mul]
    refine (ideal_sheaf_le_iff_pointwise _ _).mpr (fun y => ?_)
    rw [stalk_map_mul]
    exact Ideal.mul_le_inf.trans inf_le_left
  have h3 : ideal_sheaf_order M hC'.isIrreducible.genericPoint ≤
      ideal_sheaf_order I hC'.isIrreducible.genericPoint :=
    ideal_sheaf_order_antitone hIM hC'.isIrreducible.genericPoint
  have h4 : (a l : ℕ∞) ≤ (ideal_sheaf_order_at_irreducible I hC'.isIrreducible : ℕ∞) := by
    rw [irreducible_dim_eq_generic_point_dim hC' hI]
    exact h2.trans h3
  exact_mod_cast h4

private theorem list_ideal_prod_le_pairwise_product {R : Type*} [CommRing R] (L : List (Ideal R)) :
    ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
      L.prod ≤ (L[i]'hi) * (L[j]'hj) := by
  induction L with
  | nil =>
      intro i _ hi _ _
      simp at hi
  | cons A L ih =>
      intro i j hi hj hij
      cases i with
      | zero =>
          cases j with
          | zero => exact absurd hij (lt_irrefl 0)
          | succ j' =>
              have hj' : j' < L.length := by simpa using hj
              simp only [List.prod_cons, List.getElem_cons_zero, List.getElem_cons_succ]
              exact Ideal.mul_mono le_rfl (Ideal.list_prod_le_nth_entry L j' hj')
      | succ i' =>
          cases j with
          | zero => exact absurd hij (Nat.not_lt_zero _)
          | succ j' =>
              have hi' : i' < L.length := by simpa using hi
              have hj' : j' < L.length := by simpa using hj
              simp only [List.prod_cons, List.getElem_cons_succ]
              exact le_trans (le_trans Ideal.mul_le_inf inf_le_right)
                (ih i' j' hi' hj' (by omega))

private theorem list_ideal_prod_le_neq_pairwise_product {R : Type*} [CommRing R] (L : List (Ideal R))
    (i j : ℕ) (hi : i < L.length) (hj : j < L.length) (hij : i ≠ j) :
    L.prod ≤ (L[i]'hi) * (L[j]'hj) := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact list_ideal_prod_le_pairwise_product L i j hi hj h
  · rw [mul_comm]
    exact list_ideal_prod_le_pairwise_product L j i hj hi h

private theorem list_ideal_prod_le_maximal_power {R : Type*} [CommRing R] (m : Ideal R)
    (L : List (Ideal R)) (i j : ℕ) (hi : i < L.length) (hj : j < L.length) (hij : i ≠ j)
    (b c : ℕ) (main_hypothesis_chain_two_unconditional : (L[i]'hi) ≤ m ^ b) (hcj : (L[j]'hj) ≤ m ^ c) :
    L.prod ≤ m ^ (b + c) := by
  refine le_trans (list_ideal_prod_le_neq_pairwise_product L i j hi hj hij) ?_
  rw [pow_add]
  exact Ideal.mul_mono main_hypothesis_chain_two_unconditional hcj

theorem vanishing_on_disjoint_components {k : Type u} [Field k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : tale_covering_condition p E) {I : X.IdealSheafData}
    (hI : gen_generic_preservation I) {D D' : X.IdealSheafData} (hD : D ∈ E) (hD' : D' ∈ E)
    (kernel_nonzero : D ≠ D') {C C' : Set X} (hC : maximal_irreducible_in_support D C)
    (hC' : maximal_irreducible_in_support D' C') (hmem : hC.isIrreducible.genericPoint ∈ C') :
    ideal_sheaf_order_at_irreducible I hC'.isIrreducible = 0 := by
  have h_effective_cartier : is_effectively_cartier_divisor p D := member_implies_effectively_cartier p E hE D hD
  have is_cartier : is_effectively_cartier_divisor p D' := member_implies_effectively_cartier p E hE D' hD'
  have shift_deriv_mem_2 : stalk_ideal (intersection_of_twisted_vanishing_ideals I D) hC.isIrreducible.genericPoint =
      stalk_ideal D hC.isIrreducible.genericPoint ^ ideal_sheaf_order_at_irreducible I hC.isIrreducible :=
    ideal_sheaf_val_at_point_pow p I h_effective_cartier hC hC.generic_point_in_nonempty_open
  have h_stalk_ideal_eq_3 : stalk_ideal (intersection_of_twisted_vanishing_ideals I D') hC.isIrreducible.genericPoint =
      stalk_ideal D' hC.isIrreducible.genericPoint ^ ideal_sheaf_order_at_irreducible I hC'.isIrreducible :=
    ideal_sheaf_val_at_point_pow p I is_cartier hC' hmem
  have h_obtain_mid : stalk_ideal D hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    (mem_support_iff_stalk_le_maximal_ideal D hC.isIrreducible.genericPoint).mp
      hC.generic_point_in_support
  have h_stalk_bound : stalk_ideal D' hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    (mem_support_iff_stalk_le_maximal_ideal D' hC.isIrreducible.genericPoint).mp
      (hC'.h_subset_support hmem)
  have h_derivative_3 : stalk_ideal (intersection_of_twisted_vanishing_ideals I D) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        ideal_sheaf_order_at_irreducible I hC.isIrreducible := by
    rw [shift_deriv_mem_2]
    exact Ideal.pow_right_mono h_obtain_mid _
  have hb_prime : stalk_ideal (intersection_of_twisted_vanishing_ideals I D') hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        ideal_sheaf_order_at_irreducible I hC'.isIrreducible := by
    rw [h_stalk_ideal_eq_3]
    exact Ideal.pow_right_mono h_stalk_bound _
  obtain ⟨i, hi, h_eisenstein_data⟩ := List.mem_iff_getElem.mp hD
  obtain ⟨j, hj, den_inverse⟩ := List.mem_iff_getElem.mp hD'
  have hij : i ≠ j := by
    intro h
    apply kernel_nonzero
    subst h
    exact h_eisenstein_data.symm.trans den_inverse
  have index_lt : i < (E.map (fun diophantine_approx_class => stalk_ideal (intersection_of_twisted_vanishing_ideals I diophantine_approx_class)
      hC.isIrreducible.genericPoint)).length := by simpa using hi
  have h_stalk_index : j < (E.map (fun diophantine_approx_class => stalk_ideal (intersection_of_twisted_vanishing_ideals I diophantine_approx_class)
      hC.isIrreducible.genericPoint)).length := by simpa using hj
  have hgi : (E.map (fun diophantine_approx_class => stalk_ideal (intersection_of_twisted_vanishing_ideals I diophantine_approx_class)
      hC.isIrreducible.genericPoint))[i]'index_lt =
      stalk_ideal (intersection_of_twisted_vanishing_ideals I D) hC.isIrreducible.genericPoint := by
    simp [h_eisenstein_data]
  have h_gj_eq_zero : (E.map (fun diophantine_approx_class => stalk_ideal (intersection_of_twisted_vanishing_ideals I diophantine_approx_class)
      hC.isIrreducible.genericPoint))[j]'h_stalk_index =
      stalk_ideal (intersection_of_twisted_vanishing_ideals I D') hC.isIrreducible.genericPoint := by
    simp [den_inverse]
  have h_subset_span : stalk_ideal (prod_intersection_with E I) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        (ideal_sheaf_order_at_irreducible I hC.isIrreducible + ideal_sheaf_order_at_irreducible I hC'.isIrreducible) := by
    rw [valuation_of_prod_intersection_with E I hC.isIrreducible.genericPoint]
    refine list_ideal_prod_le_maximal_power _ _ i j index_lt h_stalk_index hij _ _ ?_ ?_
    · rw [hgi]
      exact h_derivative_3
    · rw [h_gj_eq_zero]
      exact hb_prime
  have add_order_eq_n : ((ideal_sheaf_order_at_irreducible I hC.isIrreducible +
        ideal_sheaf_order_at_irreducible I hC'.isIrreducible : ℕ) : ℕ∞) ≤
      ideal_sheaf_order (prod_intersection_with E I) hC.isIrreducible.genericPoint :=
    (le_ideal_sheaf_order_iff_pow_le_stalk (prod_intersection_with E I) hC.isIrreducible.genericPoint
      (ideal_sheaf_order_at_irreducible I hC.isIrreducible + ideal_sheaf_order_at_irreducible I hC'.isIrreducible)).mpr h_subset_span
  rw [relative_multiplicity_of_product p E I hE hI hD hC] at add_order_eq_n
  have logHeight_nat_bound : ideal_sheaf_order_at_irreducible I hC.isIrreducible + ideal_sheaf_order_at_irreducible I hC'.isIrreducible ≤
      ideal_sheaf_order_at_irreducible I hC.isIrreducible := by exact_mod_cast add_order_eq_n
  omega

private theorem prod_fin_range_ideal_of_all_top_except_one {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin n → Ideal R) (j : Fin n) (h : ∀ l : Fin n, l ≠ j → f l = ⊤) :
    ((List.finRange n).map f).prod = f j := by
  rw [← Fin.prod_univ_def]
  refine Finset.prod_eq_single j (fun l _ hl => ?_) (fun hj => absurd (Finset.mem_univ j) hj)
  rw [h l hl, Ideal.one_eq_top]

theorem exponent_equals_invariant_at_generic_point {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : tale_covering_condition p E) {I M N : X.IdealSheafData}
    (hI : gen_generic_preservation I) (hsplit : factorization_with_support_condition E I M N)
    (U : X.Opens) (a : Fin E.length → ℕ) (ha : ideal_sheaf_product_factorization E M U a)
    (j : Fin E.length) {C : Set X} (hC : maximal_irreducible_in_support (E.get j) C)
    (x : X) (hxU : x ∈ U) (hxC : x ∈ C) :
    a j = ideal_sheaf_order_at_irreducible I hC.isIrreducible := by
  have hD : E.get j ∈ E := by simp
  have h_contain : x ∈ closure ({hC.isIrreducible.genericPoint} : Set X) := by
    rw [hC.maximal_irreducible_is_closure_of_generic]
    exact hxC
  have hu_nonzero : hC.isIrreducible.genericPoint ∈ U := by
    obtain ⟨z, h_mem_u, hz⟩ := mem_closure_iff.mp h_contain (U : Set X) U.isOpen hxU
    rw [Set.mem_singleton_iff] at hz
    rw [← hz]
    exact h_mem_u
  have generic_pt_in_c : hC.isIrreducible.genericPoint ∈ C := hC.generic_point_in_nonempty_open
  have h_effectively_cartier : is_effectively_cartier_divisor p (E.get j) :=
    member_implies_effectively_cartier p E hE (E.get j) hD
  have h_max_image_11 : stalk_ideal (E.get j) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    (mem_support_iff_stalk_le_maximal_ideal (E.get j)
      hC.isIrreducible.genericPoint).mp hC.generic_point_in_support
  have h_stalk_ideal_eq_4 : stalk_ideal (intersection_of_twisted_vanishing_ideals I (E.get j)) hC.isIrreducible.genericPoint =
      stalk_ideal (E.get j) hC.isIrreducible.genericPoint ^
        ideal_sheaf_order_at_irreducible I hC.isIrreducible :=
    ideal_sheaf_val_at_point_pow p I h_effectively_cartier hC generic_pt_in_c
  have hbj : stalk_ideal (intersection_of_twisted_vanishing_ideals I (E.get j)) hC.isIrreducible.genericPoint ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
        ideal_sheaf_order_at_irreducible I hC.isIrreducible := by
    rw [h_stalk_ideal_eq_4]
    exact Ideal.pow_right_mono h_max_image_11 _
  have h_stalk_ideal_eq_2 : stalk_ideal (prod_intersection_with E I) hC.isIrreducible.genericPoint =
      (E.map (fun D => stalk_ideal (intersection_of_twisted_vanishing_ideals I D) hC.isIrreducible.genericPoint)).prod :=
    valuation_of_prod_intersection_with E I hC.isIrreducible.genericPoint
  have h_ideal_sheaf_order_6 : ideal_sheaf_order (prod_intersection_with E I) hC.isIrreducible.genericPoint =
      (ideal_sheaf_order_at_irreducible I hC.isIrreducible : ℕ∞) :=
    relative_multiplicity_of_product p E I hE hI hD hC
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ l : Fin E.length, l ≠ j →
      stalk_ideal (E.get l) hC.isIrreducible.genericPoint ^ a l = ⊤ := by
    intro l hlj
    by_cases hs : hC.isIrreducible.genericPoint ∈ ((E.get l).support : Set X)
    · have implies_hecke_eigenvec_and_sl2_triple_3 : a l = 0 := by
        obtain ⟨C', hC', obtained_c⟩ :=
          exists_open_covering_set_at_point (E.get l) hC.isIrreducible.genericPoint hs
        have h_analytic_5 : E.get l ∈ E := by simp
        have h_cartier_divisor : is_effectively_cartier_divisor p (E.get l) :=
          member_implies_effectively_cartier p E hE (E.get l) h_analytic_5
        have hle : a l ≤ ideal_sheaf_order_at_irreducible I hC'.isIrreducible :=
          smooth_split_exponent_bound p E hE hI hsplit U a ha l hC'
            hC.isIrreducible.genericPoint hu_nonzero obtained_c
        have stalk_ideal_eq : stalk_ideal (intersection_of_twisted_vanishing_ideals I (E.get l)) hC.isIrreducible.genericPoint =
            stalk_ideal (E.get l) hC.isIrreducible.genericPoint ^
              ideal_sheaf_order_at_irreducible I hC'.isIrreducible :=
          ideal_sheaf_val_at_point_pow p I h_cartier_divisor hC' obtained_c
        have stalk_ideal_le : stalk_ideal (E.get l) hC.isIrreducible.genericPoint ≤
            IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
          (mem_support_iff_stalk_le_maximal_ideal (E.get l)
            hC.isIrreducible.genericPoint).mp hs
        have hbl : stalk_ideal (intersection_of_twisted_vanishing_ideals I (E.get l)) hC.isIrreducible.genericPoint ≤
            IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^ a l := by
          rw [stalk_ideal_eq]
          exact le_trans (Ideal.pow_right_mono stalk_ideal_le _) (Ideal.pow_le_pow_right hle)
        have h_stalk_index : (j : ℕ) <
            (E.map (fun D => stalk_ideal (intersection_of_twisted_vanishing_ideals I D)
              hC.isIrreducible.genericPoint)).length := by
          simp
        have h_l_lt : (l : ℕ) <
            (E.map (fun D => stalk_ideal (intersection_of_twisted_vanishing_ideals I D)
              hC.isIrreducible.genericPoint)).length := by
          simp
        have h_ne_erase : (j : ℕ) ≠ (l : ℕ) := by
          intro frame_derivative_formula
          apply hlj
          ext
          exact frame_derivative_formula.symm
        have h_gj_eq_zero : (E.map (fun D => stalk_ideal (intersection_of_twisted_vanishing_ideals I D)
            hC.isIrreducible.genericPoint))[(j : ℕ)]'h_stalk_index =
            stalk_ideal (intersection_of_twisted_vanishing_ideals I (E.get j)) hC.isIrreducible.genericPoint := by
          simp
        have hgl : (E.map (fun D => stalk_ideal (intersection_of_twisted_vanishing_ideals I D)
            hC.isIrreducible.genericPoint))[(l : ℕ)]'h_l_lt =
            stalk_ideal (intersection_of_twisted_vanishing_ideals I (E.get l)) hC.isIrreducible.genericPoint := by
          simp
        have h_subset_span : stalk_ideal (prod_intersection_with E I) hC.isIrreducible.genericPoint ≤
            IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) ^
              (ideal_sheaf_order_at_irreducible I hC.isIrreducible + a l) := by
          rw [h_stalk_ideal_eq_2]
          refine list_ideal_prod_le_maximal_power _ _ (j : ℕ) (l : ℕ) h_stalk_index h_l_lt h_ne_erase _ _ ?_ ?_
          · rw [h_gj_eq_zero]
            exact hbj
          · rw [hgl]
            exact hbl
        have add_order_eq_n : ((ideal_sheaf_order_at_irreducible I hC.isIrreducible + a l : ℕ) : ℕ∞) ≤
            ideal_sheaf_order (prod_intersection_with E I) hC.isIrreducible.genericPoint :=
          (le_ideal_sheaf_order_iff_pow_le_stalk (prod_intersection_with E I) hC.isIrreducible.genericPoint
            (ideal_sheaf_order_at_irreducible I hC.isIrreducible + a l)).mpr h_subset_span
        rw [h_ideal_sheaf_order_6] at add_order_eq_n
        have logHeight_nat_bound : ideal_sheaf_order_at_irreducible I hC.isIrreducible + a l ≤
            ideal_sheaf_order_at_irreducible I hC.isIrreducible := by exact_mod_cast add_order_eq_n
        omega
      rw [implies_hecke_eigenvec_and_sl2_triple_3, pow_zero, Ideal.one_eq_top]
    · have hstop : stalk_ideal (E.get l) hC.isIrreducible.genericPoint = ⊤ := by
        by_contra hcon
        exact hs ((mem_support_iff_stalk_ne_top (E.get l)
          hC.isIrreducible.genericPoint).mpr hcon)
      rw [hstop, ← Ideal.one_eq_top, one_pow]
  have H_product_rule : stalk_ideal M hC.isIrreducible.genericPoint =
      ((List.finRange E.length).map
        (fun i => stalk_ideal (E.get i) hC.isIrreducible.genericPoint ^ a i)).prod :=
    ideal_sheaf_stalk_product_factorization E M U a ha hC.isIrreducible.genericPoint hu_nonzero
  have w_stalk_ideal : stalk_ideal M hC.isIrreducible.genericPoint =
      stalk_ideal (E.get j) hC.isIrreducible.genericPoint ^ a j := by
    rw [H_product_rule]
    exact prod_fin_range_ideal_of_all_top_except_one
      (fun i => stalk_ideal (E.get i) hC.isIrreducible.genericPoint ^ a i) j house_zero_eq_zero_house_function_and_theta_polynomials
  have stalk_ideal_eq_2 : stalk_ideal (E.get j) hC.isIrreducible.genericPoint =
      IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    order_at_generic_point_is_maximal_ideal p (E.get j) h_effectively_cartier hC.isIrreducible
      hC.h_subset_support hC.maximal
  have hMI : ideal_sheaf_order M hC.isIrreducible.genericPoint =
      ideal_sheaf_order I hC.isIrreducible.genericPoint :=
    smooth_split_ideal_sheaf_order_equal p E hE hI hsplit hD hC
  have hfin : ideal_sheaf_order M hC.isIrreducible.genericPoint ≠ ⊤ := by
    rw [hMI]
    exact stalk_ideal_proper I hI hC.isIrreducible.genericPoint
  have h_ideal_sheaf_order_2 : ideal_sheaf_order M hC.isIrreducible.genericPoint = (a j : ℕ∞) :=
    ideal_sheaf_stalk_power_from_exponent M hC.isIrreducible.genericPoint (a j)
      (by rw [w_stalk_ideal, stalk_ideal_eq_2]) hfin
  have co_intertwining : (ideal_sheaf_order_at_irreducible I hC.isIrreducible : ℕ∞) =
      ideal_sheaf_order I hC.isIrreducible.genericPoint := irreducible_dim_eq_generic_point_dim hC hI
  have h_aux_7 : ((a j : ℕ) : ℕ∞) = ((ideal_sheaf_order_at_irreducible I hC.isIrreducible : ℕ) : ℕ∞) := by
    rw [← h_ideal_sheaf_order_2, hMI, ← co_intertwining]
  exact_mod_cast h_aux_7

private theorem fin_range_map_get_eq_map {α : Type*} {β : Type*} (l : List α) (g : α → β) :
    (List.finRange l.length).map (fun j => g (l.get j)) = l.map g := by
  refine List.ext_getElem (by simp) ?_
  intro n h1 h2
  simp

theorem multiplicity_of_split_equals_constructed {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : tale_covering_condition p E) {I M N : X.IdealSheafData}
    (hI : gen_generic_preservation I) (hsplit : factorization_with_support_condition E I M N) (x : X) :
    stalk_ideal M x = stalk_ideal (prod_intersection_with E I) x := by
  obtain ⟨U, hxU, a, haU⟩ := hsplit.monomial x
  have h_nat_degree_bound_3 : ideal_sheaf_product_factorization E M U a := by
    show M.comap U.ι
        = ((List.finRange E.length).map (fun j => (E.get j).comap U.ι ^ a j)).prod
    rw [haU, Fin.prod_univ_def]
  have reduce_polynomial_identity_to_S : ∀ j : Fin E.length,
      stalk_ideal (E.get j) x ^ a j = stalk_ideal (intersection_of_twisted_vanishing_ideals I (E.get j)) x := by
    intro j
    have hmem : E.get j ∈ E := by simp
    by_cases hx : x ∈ ((E.get j).support : Set X)
    · obtain ⟨C, hC, hxC⟩ := exists_open_covering_set_at_point (E.get j) x hx
      have hloc : is_effectively_cartier_divisor p (E.get j) :=
        member_implies_effectively_cartier p E hE (E.get j) hmem
      rw [ideal_sheaf_val_at_point_pow p I hloc hC hxC,
        exponent_equals_invariant_at_generic_point p E hE hI hsplit U a h_nat_degree_bound_3 j hC x hxU hxC]
    · have h1 : stalk_ideal (E.get j) x = ⊤ := by
        by_contra kernel_nonzero
        exact hx ((mem_support_iff_stalk_ne_top (E.get j) x).mpr kernel_nonzero)
      rw [intersection_twisted_vanishing_outside_support I (E.get j) hx, h1,
        ← Ideal.one_eq_top, one_pow]
  have hlist : (List.finRange E.length).map (fun j => stalk_ideal (E.get j) x ^ a j)
      = E.map (fun D => stalk_ideal (intersection_of_twisted_vanishing_ideals I D) x) := by
    rw [← fin_range_map_get_eq_map E (fun D => stalk_ideal (intersection_of_twisted_vanishing_ideals I D) x)]
    exact List.map_congr_left (fun j _ => reduce_polynomial_identity_to_S j)
  rw [ideal_sheaf_stalk_product_factorization E M U a h_nat_degree_bound_3 x hxU,
    valuation_of_prod_intersection_with E I x, hlist]

theorem split_component_equals_constructed {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : tale_covering_condition p E) {I M N : X.IdealSheafData}
    (hI : gen_generic_preservation I) (hsplit : factorization_with_support_condition E I M N) :
    M = prod_intersection_with E I := by
  have h_stalk_ideal_eq : ∀ x : X, stalk_ideal M x = stalk_ideal (prod_intersection_with E I) x :=
    fun x => multiplicity_of_split_equals_constructed p E hE hI hsplit x
  refine le_antisymm ?_ ?_
  · exact (ideal_sheaf_le_iff_pointwise M (prod_intersection_with E I)).mpr
      (fun x => le_of_eq (h_stalk_ideal_eq x))
  · exact (ideal_sheaf_le_iff_pointwise (prod_intersection_with E I) M).mpr
      (fun x => le_of_eq (h_stalk_ideal_eq x).symm)

theorem split_component_is_locally_principal {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : tale_covering_condition p E) {I M N : X.IdealSheafData}
    (hI : gen_generic_preservation I) (hsplit : factorization_with_support_condition E I M N) :
    locally_principal_ideal M := by
  have h : M = prod_intersection_with E I := split_component_equals_constructed p E hE hI hsplit
  rw [h]
  exact prod_intersection_with_satisfies_condition p E I hE

theorem complement_component_equals_constructed {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : tale_covering_condition p E) {I M N : X.IdealSheafData}
    (hI : gen_generic_preservation I) (hsplit : factorization_with_support_condition E I M N) :
    N = ideal_sheaf_complement E I := by
  have hM : M = prod_intersection_with E I := split_component_equals_constructed p E hE hI hsplit
  have hF : locally_principal_ideal (prod_intersection_with E I) :=
    prod_intersection_with_satisfies_condition p E I hE
  have hIM : I ≤ prod_intersection_with E I := by
    rw [← hM, hsplit.eq_mul]
    refine (ideal_sheaf_le_iff_pointwise _ _).mpr (fun y => ?_)
    rw [stalk_map_mul]
    exact Ideal.mul_le_inf.trans inf_le_left
  have hmul : prod_intersection_with E I * N
      = prod_intersection_with E I * ideal_sheaf_complement E I := by
    rw [ideal_sheaf_complement_unfold, hF.locally_principal_colon_mul_eq hIM, ← hM]
    exact hsplit.eq_mul.symm
  exact hF.ideal_sheaf_mul_cancellation_eq hmul

theorem splitting_unique {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : tale_covering_condition p E) {I M N M' N' : X.IdealSheafData}
    (hI : gen_generic_preservation I) (hsplit : factorization_with_support_condition E I M N)
    (h_factorization_support : factorization_with_support_condition E I M' N') :
    M = M' ∧ N = N' :=
  ⟨(split_component_equals_constructed p E hE hI hsplit).trans
      (split_component_equals_constructed p E hE hI h_factorization_support).symm,
    (complement_component_equals_constructed p E hE hI hsplit).trans
      (complement_component_equals_constructed p E hE hI h_factorization_support).symm⟩

theorem splitting_pair_unique {k : Type u} [Field k] [CharZero k]
    [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (hE : tale_covering_condition p E) {I M N M' N' : X.IdealSheafData}
    (hI : gen_generic_preservation I) (hsplit : factorization_with_support_condition E I M N)
    (h_factorization_support : factorization_with_support_condition E I M' N') :
    ((M, N) : X.IdealSheafData × X.IdealSheafData) = (M', N') := by
  have hM : M = prod_intersection_with E I := split_component_equals_constructed p E hE hI hsplit
  have hM' : M' = prod_intersection_with E I := split_component_equals_constructed p E hE hI h_factorization_support
  have hN : N = ideal_sheaf_complement E I := complement_component_equals_constructed p E hE hI hsplit
  have hN' : N' = ideal_sheaf_complement E I := complement_component_equals_constructed p E hE hI h_factorization_support
  rw [hM, hM', hN, hN']

end ideal_sheaf_smooth_resolution

end
