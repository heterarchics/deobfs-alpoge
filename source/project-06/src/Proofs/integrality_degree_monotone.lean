module
public import Proofs.bounded_complexity_integrality

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
open MvPolynomial

namespace monotone_bound_integral_basis

theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem property_monotone_degree_transcendence_basis_existence_3_3 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, boolean_component_weight⟩ := hx
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift h hb, boolean_component_weight⟩

theorem good_family_degree_monotonicity (E : alg_indep_data_algebraic_independence_bounding) {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : g ≤ g') (hw : E.good_tuple_structure_truncated_gauge_approximation g w) :
    E.good_tuple_structure_truncated_gauge_approximation g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => property_monotone_degree_transcendence_basis_existence_3_3 h (hw.2.2 l)⟩

theorem integral_subalgebra_monotone {k K : Type} [Field k] [Field K] [Algebra k K] {S T : Subalgebra k K} {x : K}
    (hT : ∀ y ∈ T, IsIntegral S y) (hx : IsIntegral T x) : IsIntegral S x := by
  let M := integralClosure S K
  have alt_path_symplectic : ∀ y ∈ T, y ∈ M := fun y hy => (mem_integralClosure_iff S K).2 (hT y hy)
  let φ : T →+* M :=
    { toFun := fun y => ⟨y, alt_path_symplectic y y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra T M := φ.toAlgebra
  have : IsScalarTower T M K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact isIntegral_trans (A := M) x (hx.tower_top (A := M))

theorem element_in_subalgebra_is_integral {k K : Type} [Field k] [Field K] [Algebra k K] {S : Subalgebra k K} {x : K}
    (hx : x ∈ S) : IsIntegral S x :=
  isIntegral_algebraMap (R := S) (x := ⟨x, hx⟩)

theorem algebraic_independence_linear_combination (E : alg_indep_data_algebraic_independence_bounding) {γ ι : Type} [Fintype γ] [Fintype ι] {c : γ → E.K} {z : ι → E.K} {g g' : ℕ}
    (hg : g ≤ g') (hz : E.good_tuple_structure_truncated_gauge_approximation g z) (hi : AlgebraicIndependent (gen c) z) :
    ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.good_tuple_structure_truncated_gauge_approximation g' (fun k => ∑ i, ℓ k i * z i) ∧
      AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
      ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have group_convolution_form : (fun k => ∑ i, ((if e k = i then 1 else 0 : ℤ) : E.K) * z i) = z ∘ e := by
    funext k
    simp
  refine ⟨Fintype.card ι, fun k i => if e k = i then 1 else 0, ?_, ?_, ?_⟩
  · rw [group_convolution_form]
    refine ⟨hz.1.trans hg, ?_, fun k => property_monotone_degree_transcendence_basis_existence_3_3 hg (hz.2.2 (e k))⟩
    simpa using hz.2.1.trans hg
  · rw [group_convolution_form]
    exact hi.comp e e.injective
  · intro i
    rw [group_convolution_form]
    exact element_in_subalgebra_is_integral (Algebra.subset_adjoin ⟨e.symm i, by simp⟩)

end monotone_bound_integral_basis

open monotone_bound_integral_basis

theorem monotone_bound_integral_basis_existence : monotone_bound_integral_basis := by
  classical
  intro F hF hle E step g γ ι _ _ c z hc hz
  have tower_growth_result : ∀ n b, b ≤ F^[n] b := fun n b => Function.id_le_iterate_of_id_le hle n b
  suffices key : ∀ (m g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), Fintype.card ι = m → E.good_tuple_structure_truncated_gauge_approximation g c → E.good_tuple_structure_truncated_gauge_approximation g z →
      ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.good_tuple_structure_truncated_gauge_approximation (F^[m] g) (fun k => ∑ i, ℓ k i * z i) ∧
        AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
        ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i) from
    key _ g ι z rfl hc hz
  intro m
  induction m with
  | zero =>
    intro g ι _ z hcard hc hz
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
    exact algebraic_independence_linear_combination E (tower_growth_result 0 g) hz algebraicIndependent_empty_type
  | succ m ih =>
    intro g ι _ z hcard hc hz
    by_cases hi : AlgebraicIndependent (gen c) z
    · exact algebraic_independence_linear_combination E (tower_growth_result _ g) hz hi
    have kernel_nonzero : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨j⟩ := kernel_nonzero
    obtain ⟨n, hn, hj⟩ := step g γ ι c z j hc hz hi
    let z' : {i // i ≠ j} → E.K := fun i => z i - (n i : E.K) * z j
    have h_antidiag_card_bound : Fintype.card {i // i ≠ j} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
      simp
    have hc' : E.good_tuple_structure_truncated_gauge_approximation (F g) c := good_family_degree_monotonicity E (hle g) hc
    have hz' : E.good_tuple_structure_truncated_gauge_approximation (F g) z' :=
      ⟨hz.1.trans (hle g), (Fintype.card_subtype_le _).trans (hz.2.1.trans (hle g)), fun i => (hn i).2⟩
    obtain ⟨r, mirror_pair_fn, weighted_monomial_function, hind, hint⟩ := ih (F g) {i // i ≠ j} z' h_antidiag_card_bound hc' hz'
    let ℓ : Fin r → ι → ℤ := fun k i =>
      if h : i = j then -∑ i' : {i // i ≠ j}, mirror_pair_fn k i' * (n i' : ℤ) else mirror_pair_fn k ⟨i, h⟩
    have group_convolution_form : (fun k => ∑ i, (ℓ k i : E.K) * z i) = fun k => ∑ i, (mirror_pair_fn k i : E.K) * z' i := by
      funext k
      rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
      simp only [ℓ, z', ↓reduceDIte]
      have : ∀ i : {i // i ≠ j}, (if h : (i : ι) = j then -∑ i' : {i // i ≠ j}, mirror_pair_fn k i' * (n i' : ℤ)
          else mirror_pair_fn k ⟨i, h⟩) = mirror_pair_fn k i := fun i => by simp [i.2]
      simp only [this]
      push_cast
      simp only [mul_sub, Finset.sum_sub_distrib]
      have e : ∑ x : {i // i ≠ j}, (mirror_pair_fn k x : E.K) * ((n x : E.K) * z j) =
          (∑ x : {i // i ≠ j}, (mirror_pair_fn k x : E.K) * (n x : E.K)) * z j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e]
      ring
    refine ⟨r, ℓ, ?_, ?_, ?_⟩
    · rw [group_convolution_form, Function.iterate_succ_apply]
      exact weighted_monomial_function
    · rw [group_convolution_form]
      exact hind
    · rw [group_convolution_form]
      set A := Algebra.adjoin (gen c) (Set.range fun k => ∑ i, (mirror_pair_fn k i : E.K) * z' i)
      have h_is_integral_4 : IsIntegral A (z j) := by
        refine integral_subalgebra_monotone (T := Algebra.adjoin (gen c) (Set.range z')) ?_ hj
        intro y hy
        have hle' : Algebra.adjoin (gen c) (Set.range z') ≤ (integralClosure A E.K).restrictScalars (gen c) := by
          refine Algebra.adjoin_le ?_
          rintro _ ⟨i, rfl⟩
          exact (mem_integralClosure_iff A E.K).2 (hint i)
        exact (mem_integralClosure_iff A E.K).1 (hle' hy)
      intro i
      by_cases hij : i = j
      · subst hij
        exact h_is_integral_4
      · have hzi : z i = z' ⟨i, hij⟩ + (n i : E.K) * z j := by simp [z']
        rw [hzi]
        refine (hint ⟨i, hij⟩).add (IsIntegral.mul ?_ h_is_integral_4)
        simpa using isIntegral_algebraMap (R := A) (A := E.K) (x := (n i : A))

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
