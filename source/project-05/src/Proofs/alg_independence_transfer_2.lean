module
public import Proofs.differential_transcendence_construction
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.valuation_specialization_and_algebraic_independence
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, (bounded_poly_closure_properties_holds (Option τ) Unit g g' H H).1 h hb, hz⟩

theorem aeval_ring_hom_commute_polynomial_size_bounds {σ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (y : σ → K)
    (H : MvPolynomial σ ℤ) : aeval (f ∘ y) H = f (aeval y H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem algebraic_dependence_injective_pullback {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (hf : Function.Injective f)
    {y : τ → K} {x : K} {g : ℕ} (h : bounded_dependence_with_constant g (f ∘ y) (f x)) : bounded_dependence_with_constant g y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  have e : (fun o : Option τ => o.elim (f x) (f ∘ y)) = f ∘ fun o : Option τ => o.elim x y := by
    funext o; cases o <;> rfl
  rw [map_zero, ← aeval_ring_hom_commute_polynomial_size_bounds, ← e]
  exact hz

namespace sum_type_index_algebraic_independence

variable {K : Type} [Field K] [CharZero K] {J ι : Type}

def sum_type_index_set (A : Finset J) (T' : Finset ι) : Set (J ⊕ ι) :=
  Sum.inl '' (A : Set J) ∪ Sum.inr '' (T' : Set ι)

theorem sum_elim_image_eq_range_embedded_finset_independence (Y : J → K) (ξ : ι → K) (A : Finset J) (T' : Finset ι) :
    Sum.elim Y ξ '' sum_type_index_set A T' = Set.range (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) := by
  ext z
  simp only [sum_type_index_set, Set.image_union, Set.image_image, Sum.elim_inl, Sum.elim_inr, Set.Sum.elim_range,
    Set.mem_union, Set.mem_image, Set.mem_range, Finset.mem_coe, Subtype.exists, exists_prop]

theorem algebraic_indep_on_implies_independent (Y : J → K) (ξ : ι → K) (A : Finset J) (T' : Finset ι)
    (h : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sum_type_index_set A T')) :
    AlgebraicIndependent ℚ (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) := by
  let g : A ⊕ T' → sum_type_index_set A T' := Sum.elim (fun j => ⟨Sum.inl j, Or.inl ⟨j, j.2, rfl⟩⟩)
    (fun t => ⟨Sum.inr t, Or.inr ⟨t, t.2, rfl⟩⟩)
  have hg : Function.Injective g := by
    rintro (a | a) (b | b) hab <;> have h := congrArg Subtype.val hab <;>
      simp only [g, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))
  convert h.comp g hg using 1
  funext z
  rcases z with z | z <;> rfl

end sum_type_index_algebraic_independence

open sum_type_index_algebraic_independence in
theorem exists_wronskian_pair_injective {K : Type} [Field K] [CharZero K] {γ ι : Type} [Fintype γ] [Fintype ι] (Y : γ → K)
    (ξ : ι → K) :
    ∃ (U : Finset γ) (T : Finset ι), AlgebraicIndependent ℚ (Sum.elim (fun u : U => Y u) fun t : T => ξ t) ∧
      (∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun u : U => Y u)) (Y j)) ∧
      ∀ i, IsAlgebraic (Algebra.adjoin ℚ (Set.range (Sum.elim (fun u : U => Y u) fun t : T => ξ t))) (ξ i) := by
  classical
  obtain ⟨A, hA, h_a_in_span⟩ := Finset.exists_max_image
    (Finset.univ.filter fun A : Finset γ => AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sum_type_index_set A ∅)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simp only [sum_type_index_set, Finset.coe_empty, Set.image_empty, Set.union_empty]
      exact algebraicIndependent_empty_type⟩⟩
  have coeff_is_algebraic : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sum_type_index_set A ∅) := (Finset.mem_filter.1 hA).2
  have h_y_algebraic : ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun u : A => Y u)) (Y j) := by
    intro j
    have hr : Set.range (fun j : A => Y j) = Sum.elim Y ξ '' sum_type_index_set A ∅ := by
      rw [sum_elim_image_eq_range_embedded_finset_independence]; ext z; simp
    by_cases hj : j ∈ A
    · exact isAlgebraic_algebraMap (⟨Y j, Algebra.subset_adjoin ⟨⟨j, hj⟩, rfl⟩⟩ :
        Algebra.adjoin ℚ (Set.range fun j : A => Y j))
    · by_contra pred_trace
      have h_algebraic_indep : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sum_type_index_set (insert j A) ∅) := by
        have : sum_type_index_set (insert j A) (∅ : Finset ι) = insert (Sum.inl j) (sum_type_index_set A ∅) := by
          simp [sum_type_index_set, Set.image_insert_eq]
        rw [this]
        exact coeff_is_algebraic.insert (by rw [← hr]; exact pred_trace)
      have := h_a_in_span (insert j A) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h_algebraic_indep⟩)
      rw [Finset.card_insert_of_notMem hj] at this
      omega
  obtain ⟨B, h_exists_5, hBmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun B : Finset ι => AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sum_type_index_set A B)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, coeff_is_algebraic⟩⟩
  have hBi : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sum_type_index_set A B) := (Finset.mem_filter.1 h_exists_5).2
  refine ⟨A, B, algebraic_indep_on_implies_independent Y ξ A B hBi, h_y_algebraic, fun i => ?_⟩
  by_cases hi : i ∈ B
  · exact isAlgebraic_algebraMap (⟨ξ i, Algebra.subset_adjoin ⟨Sum.inr ⟨i, hi⟩, rfl⟩⟩ :
      Algebra.adjoin ℚ (Set.range (Sum.elim (fun u : A => Y u) fun t : B => ξ t)))
  · by_contra pred_trace
    have h_algebraic_indep : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sum_type_index_set A (insert i B)) := by
      have : sum_type_index_set A (insert i B) = insert (Sum.inr i) (sum_type_index_set A B) := by
        simp [sum_type_index_set, Set.image_insert_eq, Set.union_insert]
      rw [this]
      exact hBi.insert (by rw [sum_elim_image_eq_range_embedded_finset_independence]; exact pred_trace)
    have := hBmax (insert i B) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h_algebraic_indep⟩)
    rw [Finset.card_insert_of_notMem hi] at this
    omega

theorem eval_optionEquivLeft_aeval {β Ω E : Type} [CommRing Ω] [CommRing E] [Algebra E Ω]
    (H : MvPolynomial (Option β) ℤ) (a : Ω) (v : β → Ω) :
    ((optionEquivLeft ℤ β H).map (MvPolynomial.map (Int.castRingHom E))).eval₂ (aeval v).toRingHom a =
      aeval (fun o : Option β => o.elim a v) H := by
  induction H using MvPolynomial.induction_on with
  | C n =>
    rw [optionEquivLeft_C, Polynomial.map_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p o hp =>
    cases o <;> simp_all [Polynomial.map_mul, Polynomial.eval₂_mul, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem nested_aeval_composition {E L γ ι : Type} [Field E] [Field L] [Algebra E L] (c : γ → E) (y : ι → L)
    (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (aeval (Sum.elim (fun j => C (c j)) X) f : MvPolynomial ι E) =
      aeval (Sum.elim (fun j => algebraMap E L (c j)) y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem algebraic_dependence_transfer_valuation_specialization_and_algebraic_independence {E K₀ γ ι : Type} [Field E] [Field K₀] [Algebra E K₀] (c : γ → E) (poly_family : ι → K₀)
    (x : ι → E) (h : def_specialization E poly_family x) (f : MvPolynomial (γ ⊕ ι) ℤ)
    (hf : aeval (Sum.elim (fun j => algebraMap E K₀ (c j)) poly_family) f = 0) : aeval (Sum.elim c x) f = 0 := by
  have h1 := h _ ((nested_aeval_composition c poly_family f).trans hf)
  rw [nested_aeval_composition c x f] at h1
  simpa using h1

end valuation_height_bounds_4.derivation_height_main.valuation_specialization_and_algebraic_independence
