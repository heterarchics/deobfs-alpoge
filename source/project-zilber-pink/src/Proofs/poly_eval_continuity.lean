module

public import Proofs.continuous_root_bound
import Proofs.nonvanishing_locus_connected
import Proofs.entire_growth_polynomial
import Proofs.implicit_function_roots
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Polynomial Filter Topology

private theorem eval_polynomial_mv_expansion {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) :
    eval_poly_at_point_gaussian_theta_transformations F s y =
      ∑ i ∈ Finset.range (F.natDegree + 1), MvPolynomial.eval s (F.coeff i) * y ^ i := by
  rw [eval_poly_at_point_gaussian_theta_transformations, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
  simp only [coeff_map]

private theorem polynomial_evaluation_continuity {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous (fun p : (Fin d → ℂ) × ℂ => eval_poly_at_point_gaussian_theta_transformations F p.1 p.2) := by
  simp only [eval_polynomial_mv_expansion]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval (F.coeff i)).comp continuous_fst).mul (continuous_snd.pow i)

private theorem eval_polynomial_composition_continuous {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    {f : (Fin d → ℂ) → ℂ} {U : Set (Fin d → ℂ)} (hf : ContinuousOn f U) :
    ContinuousOn (fun s => eval_poly_at_point_gaussian_theta_transformations F s (f s)) U :=
  (polynomial_evaluation_continuity F).comp_continuousOn (continuousOn_id.prodMk hf)

private theorem eval_mul_multiplicative_gaussian_theta_transformations {d : ℕ} (A B : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) : eval_poly_at_point_gaussian_theta_transformations (A * B) s y = eval_poly_at_point_gaussian_theta_transformations A s y * eval_poly_at_point_gaussian_theta_transformations B s y := by
  simp [eval_poly_at_point_gaussian_theta_transformations, Polynomial.map_mul]

private def difference_quotient_kernel_gaussian_theta_transformations {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (F.natDegree + 1),
    MvPolynomial.eval s (F.coeff i) * ∑ j ∈ Finset.range i, y ^ j * z ^ (i - 1 - j)

private theorem eval_polynomial_difference_factorization {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y z : ℂ) :
    eval_poly_at_point_gaussian_theta_transformations F s y - eval_poly_at_point_gaussian_theta_transformations F s z = (y - z) * difference_quotient_kernel_gaussian_theta_transformations F s y z := by
  rw [eval_polynomial_mv_expansion, eval_polynomial_mv_expansion, difference_quotient_kernel_gaussian_theta_transformations, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul]
  ring

private theorem difference_quotient_kernel_continuous {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous (fun p : (Fin d → ℂ) × ℂ × ℂ => difference_quotient_kernel_gaussian_theta_transformations F p.1 p.2.1 p.2.2) := by
  simp only [difference_quotient_kernel_gaussian_theta_transformations]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul
      (continuous_finsetSum _ fun j _ =>
        ((continuous_fst.comp continuous_snd).pow j).mul
          ((continuous_snd.comp continuous_snd).pow _))

private theorem difference_quotient_limit_is_derivative {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ))
    (s : Fin d → ℂ) (y : ℂ) : difference_quotient_kernel_gaussian_theta_transformations F s y y = eval_poly_at_point_gaussian_theta_transformations (derivative F) s y := by
  rw [difference_quotient_kernel_gaussian_theta_transformations, eval_poly_at_point_gaussian_theta_transformations, ← derivative_map, derivative_eval,
    sum_over_range' _ (fun n => by simp) (F.natDegree + 1) (Nat.lt_succ_of_le natDegree_map_le)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∑ j ∈ Finset.range i, y ^ j * y ^ (i - 1 - j) = i * y ^ (i - 1) := by
    rw [Finset.sum_congr rfl (g := fun _ => y ^ (i - 1)) fun j hj => by
      rw [← pow_add]
      congr 1
      have := Finset.mem_range.mp hj
      omega]
    simp
  rw [h, coeff_map]
  ring

private theorem bezout_identity_for_irreducible_monic {d : ℕ} (A B : Polynomial (MvPolynomial (Fin d) ℂ))
    (hA : A.natDegree ≠ 0)
    (h : IsCoprime
      (A.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))))
      (B.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))))) :
    ∃ (δ : MvPolynomial (Fin d) ℂ) (p q : Polynomial (MvPolynomial (Fin d) ℂ)), δ ≠ 0 ∧
      A * p + B * q = C δ := by
  obtain ⟨p, q, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant A B le_rfl le_rfl (Or.inl hA)
  refine ⟨_, p, q, ?_, e⟩
  intro h0
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ)
      (FractionRing (MvPolynomial (Fin d) ℂ))) := IsFractionRing.injective _ _
  have hres := resultant_map_map A B A.natDegree B.natDegree
    (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ)))
  rw [h0, map_zero, ← natDegree_map_eq_of_injective hinj A,
    ← natDegree_map_eq_of_injective hinj B] at hres
  exact (resultant_eq_zero_iff.mp hres).2 h

private theorem nonvanishing_from_bezout {d : ℕ} {A B p q : Polynomial (MvPolynomial (Fin d) ℂ)}
    {δ : MvPolynomial (Fin d) ℂ} (e : A * p + B * q = C δ) {s : Fin d → ℂ}
    (hs : MvPolynomial.eval s δ ≠ 0) {y : ℂ} (hA : eval_poly_at_point_gaussian_theta_transformations A s y = 0) : eval_poly_at_point_gaussian_theta_transformations B s y ≠ 0 := by
  intro hB
  have h := congrArg (fun P => eval_poly_at_point_gaussian_theta_transformations P s y) e
  simp only [eval_poly_at_point_gaussian_theta_transformations, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add,
    eval_mul, eval_C] at h hA hB
  rw [hA, hB] at h
  exact hs (by simpa using h.symm)

private theorem separable_from_bezout_derivative {d : ℕ} {F p q : Polynomial (MvPolynomial (Fin d) ℂ)}
    {δ : MvPolynomial (Fin d) ℂ} (e : F * p + derivative F * q = C δ) {s : Fin d → ℂ}
    (hs : MvPolynomial.eval s δ ≠ 0) : (F.map (MvPolynomial.eval s)).Separable := by
  have e' := congrArg (Polynomial.map (MvPolynomial.eval s)) e
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map] at e'
  have hC : C (MvPolynomial.eval s δ)⁻¹ * C (MvPolynomial.eval s δ) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hs, C_1]
  refine ⟨p.map (MvPolynomial.eval s) * C (MvPolynomial.eval s δ)⁻¹,
    q.map (MvPolynomial.eval s) * C (MvPolynomial.eval s δ)⁻¹, ?_⟩
  linear_combination C (MvPolynomial.eval s δ)⁻¹ * e' + hC

private theorem zero_on_dense_subvariety {d : ℕ} {D δ : MvPolynomial (Fin d) ℂ} (hδ : δ ≠ 0)
    {g : (Fin d → ℂ) → ℂ} (hg : ContinuousOn g {s | MvPolynomial.eval s D ≠ 0})
    (h : ∀ s, MvPolynomial.eval s D ≠ 0 → MvPolynomial.eval s δ ≠ 0 → g s = 0) :
    ∀ s, MvPolynomial.eval s D ≠ 0 → g s = 0 := by
  intro s₀ hs₀
  by_contra hg₀
  have hU : IsOpen {s : Fin d → ℂ | MvPolynomial.eval s D ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval D) continuous_const
  have hW := hg.isOpen_inter_preimage hU (isOpen_compl_singleton (x := (0 : ℂ)))
  have homogeneous_form_eval_diophantine_approximation_main_2 : (fun s => MvPolynomial.eval s δ) =ᶠ[𝓝 s₀] 0 := by
    filter_upwards [hW.mem_nhds ⟨hs₀, hg₀⟩] with s hs
    by_contra kernel_nonzero
    exact hs.2 (h s hs.1 kernel_nonzero)
  have cubic_diophantine_bound_for_helper_fn := (AnalyticOnNhd.eval_mvPolynomial δ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ s₀) homogeneous_form_eval_diophantine_approximation_main_2
  exact hδ (MvPolynomial.funext fun s => by simpa using cubic_diophantine_bound_for_helper_fn (Set.mem_univ s))

private theorem monic_irreducible_maps_to_irreducible {d : ℕ} {A : Polynomial (MvPolynomial (Fin d) ℂ)}
    (hA : A.Monic) (hirr : Irreducible A) :
    Irreducible
      (A.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ)))) :=
  hA.irreducible_iff_irreducible_map_fraction_map.mp hirr

private theorem monic_irreducible_nonconstant {d : ℕ}
    {A : Polynomial (MvPolynomial (Fin d) ℂ)} (hA : A.Monic) (hirr : Irreducible A) :
    A.natDegree ≠ 0 := fun h0 =>
  hirr.not_isUnit (by rw [eq_one_of_monic_natDegree_zero hA h0]; exact isUnit_one)

private theorem root_implies_polynomial_evaluation {d : ℕ} {D : MvPolynomial (Fin d) ℂ}
    {Q : Polynomial (MvPolynomial (Fin d) ℂ)} {f : (Fin d → ℂ) → ℂ} (hD : D ≠ 0) (hQ : Q.Monic)
    (hirr : Irreducible Q)
    (bounded_integral_power_and_root : ∀ s, MvPolynomial.eval s D ≠ 0 → eval_poly_at_point_gaussian_theta_transformations Q s (f s) = 0)
    (hf : ContinuousOn f {s | MvPolynomial.eval s D ≠ 0}) :
    ∃ c : MvPolynomial (Fin d) ℂ, ∀ s, MvPolynomial.eval s D ≠ 0 → f s = MvPolynomial.eval s c := by
  have total_coeff_degree := monic_irreducible_nonconstant hQ hirr
  have h_separable_adjoin_2 := (monic_irreducible_maps_to_irreducible hQ hirr).separable
  obtain ⟨δ, p, q, hδ, e⟩ := bezout_identity_for_irreducible_monic Q (derivative Q) total_coeff_degree
    (by rw [← derivative_map]; exact h_separable_adjoin_2)
  have h_e_eq_zero : D * δ ≠ 0 := mul_ne_zero hD hδ
  have h_trans_2 : ∀ s, MvPolynomial.eval s (D * δ) ≠ 0 →
      MvPolynomial.eval s D ≠ 0 ∧ MvPolynomial.eval s δ ≠ 0 := fun s hs => by
    rw [map_mul] at hs
    exact ⟨left_ne_zero_of_mul hs, right_ne_zero_of_mul hs⟩
  have hconn := combined_geometry_main_result nonvanishing_locus_connected_gaussian_theta_transformations_3
    bounded_holomorphic_extension_main d Q (D * δ) hQ hirr h_e_eq_zero
    (fun s hs => separable_from_bezout_derivative e (h_trans_2 s hs).2)
  have hV : IsOpen {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0} :=
    isOpen_ne_fun ((MvPolynomial.continuous_eval _).comp continuous_fst) continuous_const
  have hfp : ContinuousOn (fun p : (Fin d → ℂ) × ℂ => f p.1)
      {p | MvPolynomial.eval p.1 (D * δ) ≠ 0} :=
    hf.comp continuous_fst.continuousOn fun p hp => (h_trans_2 p.1 hp).1
  have hu : IsOpen {p : (Fin d → ℂ) × ℂ |
      MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ difference_quotient_kernel_gaussian_theta_transformations Q p.1 p.2 (f p.1) ≠ 0} :=
    ((difference_quotient_kernel_continuous Q).comp_continuousOn
      (continuousOn_fst.prodMk (continuousOn_snd.prodMk hfp))).isOpen_inter_preimage hV
      isOpen_compl_singleton
  have boolean_component_weight : IsOpen {p : (Fin d → ℂ) × ℂ |
      MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ p.2 - f p.1 ≠ 0} :=
    (continuousOn_snd.sub hfp).isOpen_inter_preimage hV isOpen_compl_singleton
  have hcover : {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧
      eval_poly_at_point_gaussian_theta_transformations Q p.1 p.2 = 0} ⊆
      {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ difference_quotient_kernel_gaussian_theta_transformations Q p.1 p.2 (f p.1) ≠ 0} ∪
      {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ p.2 - f p.1 ≠ 0} := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    by_cases hyf : y = f s
    · left
      refine ⟨hs, ?_⟩
      simp only
      rw [← hyf, difference_quotient_limit_is_derivative]
      exact nonvanishing_from_bezout e (h_trans_2 s hs).2 hy
    · exact Or.inr ⟨hs, sub_ne_zero.mpr hyf⟩
  have hdisj : {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧
      eval_poly_at_point_gaussian_theta_transformations Q p.1 p.2 = 0} ∩
      ({p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ difference_quotient_kernel_gaussian_theta_transformations Q p.1 p.2 (f p.1) ≠ 0} ∩
      {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ p.2 - f p.1 ≠ 0}) = ∅ := by
    ext ⟨s, y⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hs, hy⟩, ⟨-, hH⟩, ⟨-, kernel_nonzero⟩⟩
    have h := eval_polynomial_difference_factorization Q s y (f s)
    rw [hy, bounded_integral_power_and_root s (h_trans_2 s hs).1, sub_zero] at h
    exact (mul_ne_zero kernel_nonzero hH) h.symm
  have cubic_diophantine_bound_for_helper_fn : ∀ s y, MvPolynomial.eval s (D * δ) ≠ 0 → eval_poly_at_point_gaussian_theta_transformations Q s y = 0 → y = f s := by
    rcases (isPreconnected_iff_subset_of_disjoint.mp hconn.isPreconnected) _ _ hu boolean_component_weight hcover
      hdisj with h | h
    · intro s y hs hy
      by_contra kernel_nonzero
      have hm : (s, y) ∈ {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧
          eval_poly_at_point_gaussian_theta_transformations Q p.1 p.2 = 0} ∩
          ({p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧
            difference_quotient_kernel_gaussian_theta_transformations Q p.1 p.2 (f p.1) ≠ 0} ∩
          {p : (Fin d → ℂ) × ℂ | MvPolynomial.eval p.1 (D * δ) ≠ 0 ∧ p.2 - f p.1 ≠ 0}) :=
        ⟨⟨hs, hy⟩, h ⟨hs, hy⟩, hs, sub_ne_zero.mpr kernel_nonzero⟩
      rw [hdisj] at hm
      exact hm
    · exfalso
      obtain ⟨⟨s, y⟩, hs, -⟩ := hconn.nonempty
      exact (@h (s, f s) ⟨hs, bounded_integral_power_and_root s (h_trans_2 s hs).1⟩).2 (sub_self _)
  obtain ⟨⟨s₀, y₀⟩, hs₀, -⟩ := hconn.nonempty
  have h_last_component_30 : Q.natDegree = 1 := by
    have hsep := separable_from_bezout_derivative e (h_trans_2 s₀ hs₀).2
    have kernel_nonzero : Q.map (MvPolynomial.eval s₀) ≠ 0 := (hQ.map _).ne_zero
    have hsub : (Q.map (MvPolynomial.eval s₀)).roots ⊆ {f s₀} := fun x hx => by
      rw [Multiset.mem_singleton]
      exact cubic_diophantine_bound_for_helper_fn s₀ x hs₀ ((mem_roots kernel_nonzero).mp hx)
    have hle := Multiset.card_le_card ((Multiset.le_iff_subset (nodup_roots hsep)).mpr hsub)
    rw [IsAlgClosed.card_roots_eq_natDegree, hQ.natDegree_map, Multiset.card_singleton] at hle
    omega
  refine ⟨-Q.coeff 0, zero_on_dense_subvariety (g := fun s => f s - MvPolynomial.eval s (-Q.coeff 0))
    hδ (hf.sub (MvPolynomial.continuous_eval _).continuousOn) ?_ |> fun h s hs =>
      sub_eq_zero.mp (h s hs)⟩
  intro s hs h_comp_witness
  have h := bounded_integral_power_and_root s hs
  rw [eval_poly_at_point_gaussian_theta_transformations, hQ.eq_X_add_C h_last_component_30] at h
  simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eval_add, eval_X,
    eval_C] at h
  simp only [map_neg]
  linear_combination h

private theorem coprime_product_root_split {d : ℕ} {D : MvPolynomial (Fin d) ℂ}
    {A B : Polynomial (MvPolynomial (Fin d) ℂ)} {f : (Fin d → ℂ) → ℂ} (hD : D ≠ 0)
    (hA : A.natDegree ≠ 0)
    (hcop : IsCoprime
      (A.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))))
      (B.map (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ)))))
    (bounded_integral_power_and_root : ∀ s, MvPolynomial.eval s D ≠ 0 → eval_poly_at_point_gaussian_theta_transformations (A * B) s (f s) = 0)
    (hf : ContinuousOn f {s | MvPolynomial.eval s D ≠ 0}) :
    (∀ s, MvPolynomial.eval s D ≠ 0 → eval_poly_at_point_gaussian_theta_transformations A s (f s) = 0) ∨
      (∀ s, MvPolynomial.eval s D ≠ 0 → eval_poly_at_point_gaussian_theta_transformations B s (f s) = 0) := by
  obtain ⟨δ, p, q, hδ, e⟩ := bezout_identity_for_irreducible_monic A B hA hcop
  have h_e_eq_zero : D * δ ≠ 0 := mul_ne_zero hD hδ
  have h_trans_2 : ∀ s, MvPolynomial.eval s (D * δ) ≠ 0 →
      MvPolynomial.eval s D ≠ 0 ∧ MvPolynomial.eval s δ ≠ 0 := fun s hs => by
    rw [map_mul] at hs
    exact ⟨left_ne_zero_of_mul hs, right_ne_zero_of_mul hs⟩
  have hDE : ∀ s, MvPolynomial.eval s D ≠ 0 → MvPolynomial.eval s δ ≠ 0 →
      MvPolynomial.eval s (D * δ) ≠ 0 := fun s h1 h2 => by
    rw [map_mul]
    exact mul_ne_zero h1 h2
  have hconn := nonvanishing_locus_connected_gaussian_theta_transformations_3 d (D * δ) h_e_eq_zero
  have hV : IsOpen {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have h_f_property : ContinuousOn f {s | MvPolynomial.eval s (D * δ) ≠ 0} :=
    hf.mono fun s hs => (h_trans_2 s hs).1
  have hu : IsOpen {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ eval_poly_at_point_gaussian_theta_transformations A s (f s) ≠ 0} :=
    (eval_polynomial_composition_continuous A h_f_property).isOpen_inter_preimage hV isOpen_compl_singleton
  have boolean_component_weight : IsOpen {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ eval_poly_at_point_gaussian_theta_transformations B s (f s) ≠ 0} :=
    (eval_polynomial_composition_continuous B h_f_property).isOpen_inter_preimage hV isOpen_compl_singleton
  have hcover : {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0} ⊆
      {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ eval_poly_at_point_gaussian_theta_transformations A s (f s) ≠ 0} ∪
      {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ eval_poly_at_point_gaussian_theta_transformations B s (f s) ≠ 0} := by
    intro s hs
    by_cases hAs : eval_poly_at_point_gaussian_theta_transformations A s (f s) = 0
    · exact Or.inr ⟨hs, nonvanishing_from_bezout e (h_trans_2 s hs).2 hAs⟩
    · exact Or.inl ⟨hs, hAs⟩
  have hdisj : {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0} ∩
      ({s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ eval_poly_at_point_gaussian_theta_transformations A s (f s) ≠ 0} ∩
      {s : Fin d → ℂ | MvPolynomial.eval s (D * δ) ≠ 0 ∧ eval_poly_at_point_gaussian_theta_transformations B s (f s) ≠ 0}) = ∅ := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hs, ⟨-, hAs⟩, ⟨-, hBs⟩⟩
    have h := bounded_integral_power_and_root s (h_trans_2 s hs).1
    rw [eval_mul_multiplicative_gaussian_theta_transformations] at h
    exact mul_ne_zero hAs hBs h
  rcases (isPreconnected_iff_subset_of_disjoint.mp hconn.isPreconnected) _ _ hu boolean_component_weight hcover
    hdisj with h | h
  · refine Or.inr (zero_on_dense_subvariety hδ (eval_polynomial_composition_continuous B hf) fun s hs h_comp_witness => ?_)
    have hr := bounded_integral_power_and_root s hs
    rw [eval_mul_multiplicative_gaussian_theta_transformations] at hr
    exact (mul_eq_zero.mp hr).resolve_left (h (hDE s hs h_comp_witness)).2
  · refine Or.inl (zero_on_dense_subvariety hδ (eval_polynomial_composition_continuous A hf) fun s hs h_comp_witness => ?_)
    have hr := bounded_integral_power_and_root s hs
    rw [eval_mul_multiplicative_gaussian_theta_transformations] at hr
    exact (mul_eq_zero.mp hr).resolve_right (h (hDE s hs h_comp_witness)).2

private theorem non_irreducible_monic_factors {d : ℕ} {Q : Polynomial (MvPolynomial (Fin d) ℂ)}
    (hQ : Q.Monic) (h0 : Q.natDegree ≠ 0) (hirr : ¬ Irreducible Q) :
    ∃ A B : Polynomial (MvPolynomial (Fin d) ℂ), Q = A * B ∧ A.Monic ∧ B.Monic ∧
      Irreducible A ∧ A.natDegree < Q.natDegree ∧ B.natDegree < Q.natDegree := by
  have hunit : ¬ IsUnit Q := fun hu => h0 (by rw [hQ.isUnit_iff.mp hu, natDegree_one])
  obtain ⟨A₀, hA₀, B₀, h_irreducible_factor⟩ := WfDvdMonoid.exists_irreducible_factor hunit hQ.ne_zero
  have hlc : A₀.leadingCoeff * B₀.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← h_irreducible_factor, hQ.leadingCoeff]
  obtain ⟨u, hu⟩ := IsUnit.of_mul_eq_one _ hlc
  have hA : (A₀ * C (↑u⁻¹ : MvPolynomial (Fin d) ℂ)).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, ← hu, Units.mul_inv]
  have hAB : Q =
      A₀ * C (↑u⁻¹ : MvPolynomial (Fin d) ℂ) * (C (↑u : MvPolynomial (Fin d) ℂ) * B₀) := by
    rw [h_irreducible_factor, mul_assoc, ← mul_assoc (C _), ← C_mul, Units.inv_mul, C_1, one_mul]
  have hB : (C (↑u : MvPolynomial (Fin d) ℂ) * B₀).Monic := hA.of_mul_monic_left (hAB ▸ hQ)
  have irreducible_product : Irreducible (A₀ * C (↑u⁻¹ : MvPolynomial (Fin d) ℂ)) :=
    (associated_mul_unit_right A₀ _ (isUnit_C.mpr u⁻¹.isUnit)).irreducible hA₀
  have normalized_cross_term := monic_irreducible_nonconstant hA irreducible_product
  have h_l1_norm_height : (C (↑u : MvPolynomial (Fin d) ℂ) * B₀).natDegree ≠ 0 := fun h => hirr (by
    rw [hAB, eq_one_of_monic_natDegree_zero hB h, mul_one]
    exact irreducible_product)
  have total_coeff_degree : Q.natDegree = (A₀ * C (↑u⁻¹ : MvPolynomial (Fin d) ℂ)).natDegree +
      (C (↑u : MvPolynomial (Fin d) ℂ) * B₀).natDegree := by
    rw [hAB]
    exact hA.natDegree_mul hB
  exact ⟨_, _, hAB, hA, hB, irreducible_product, by omega, by omega⟩

private theorem monic_root_by_degree_induction {d : ℕ} {D : MvPolynomial (Fin d) ℂ}
    {f : (Fin d → ℂ) → ℂ} (hD : D ≠ 0) (hf : ContinuousOn f {s | MvPolynomial.eval s D ≠ 0})
    (n : ℕ) :
    ∀ Q : Polynomial (MvPolynomial (Fin d) ℂ), Q.natDegree = n → Q.Monic →
      (∀ s, MvPolynomial.eval s D ≠ 0 → eval_poly_at_point_gaussian_theta_transformations Q s (f s) = 0) →
      ∃ c : MvPolynomial (Fin d) ℂ, ∀ s, MvPolynomial.eval s D ≠ 0 →
        f s = MvPolynomial.eval s c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q hn hQ bounded_integral_power_and_root
  by_cases hirr : Irreducible Q
  · exact root_implies_polynomial_evaluation hD hQ hirr bounded_integral_power_and_root hf
  by_cases h0 : Q.natDegree = 0
  · refine ⟨0, fun s hs => ?_⟩
    have h := bounded_integral_power_and_root s hs
    rw [eq_one_of_monic_natDegree_zero hQ h0] at h
    simp [eval_poly_at_point_gaussian_theta_transformations] at h
  obtain ⟨A, B, hAB, hA, hB, irreducible_product, normalized_cross_term, h_l1_norm_height⟩ := non_irreducible_monic_factors hQ h0 hirr
  subst hn
  by_cases hdvd : A ∣ B
  · obtain ⟨B₂, hB₂⟩ := hdvd
    refine ih _ h_l1_norm_height B rfl hB fun s hs => ?_
    have h := bounded_integral_power_and_root s hs
    rw [hAB, eval_mul_multiplicative_gaussian_theta_transformations, hB₂, eval_mul_multiplicative_gaussian_theta_transformations] at h
    rw [hB₂, eval_mul_multiplicative_gaussian_theta_transformations]
    rcases mul_eq_zero.mp h with h | h
    · rw [h, zero_mul]
    · exact h
  · have hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ)
        (FractionRing (MvPolynomial (Fin d) ℂ))) := IsFractionRing.injective _ _
    have hcop := (monic_irreducible_maps_to_irreducible hA irreducible_product).coprime_iff_not_dvd.mpr
      fun h => hdvd ((map_dvd_map _ hinj hA).mp h)
    rcases coprime_product_root_split hD (monic_irreducible_nonconstant hA irreducible_product) hcop
      (fun s hs => by rw [← hAB]; exact bounded_integral_power_and_root s hs) hf with h | h
    · exact ih _ normalized_cross_term A rfl hA h
    · exact ih _ h_l1_norm_height B rfl hB h

public theorem main_continuous_root_polynomialization_holds : continuous_root_polynomialization_prop := by
  intro d D Q f hD hQ bounded_integral_power_and_root hf
  exact monic_root_by_degree_induction hD hf _ Q rfl hQ bounded_integral_power_and_root

end bounded_height_framework.gaussian_theta_transformations
