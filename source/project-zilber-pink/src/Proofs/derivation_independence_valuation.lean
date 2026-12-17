import Mathlib
import Proofs.frobenius_valuation_index

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift

section filtered_subalgebra_def
variable (T : structure_equiv_lift)

theorem evaluation_injective_derivations_valuations_frobenius_3 (f : T.R) (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn algebraic_closure_Q_in_C id ({f} : Set T.R) := (linearIndepOn_singleton_iff algebraic_closure_Q_in_C).2 hf
  have h2 := T.ind {f} h1
  have h3 := (linearIndepOn_singleton_iff ℂ).1 h2
  apply h3
  funext x
  exact h x

theorem independent_sum_zero_implies_each_zero (g : ℕ → T.R) (L : ℕ) (hg : ∀ j, T.cyclic_vector_property_cartan_subalgebra_spectral j (g j))
    (hs : ∑ j ∈ Finset.range L, g j = 0) (j : ℕ) (hj : j < L) : g j = 0 := by
  apply evaluation_injective_derivations_valuations_frobenius_3
  intro x
  let P : Polynomial ℂ := ∑ i ∈ Finset.range L, Polynomial.C (T.ev x (g i)) * Polynomial.X ^ i
  have bounded_integral_power_and_root : ∀ s : ℂ, s ≠ 0 → P.eval s = 0 := by
    intro s hs0
    have e : ∀ i, T.ev (Units.mk0 s hs0 • x) (g i) = s ^ i * T.ev x (g i) := fun i => hg i _ x
    have h0 : T.ev (Units.mk0 s hs0 • x) (∑ i ∈ Finset.range L, g i) = 0 := by rw [hs, map_zero]
    rw [map_sum] at h0
    simp only [e] at h0
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h0]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono _ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro s hs
    exact bounded_integral_power_and_root s hs
  have hc := congrArg (fun q => Polynomial.coeff q j) hP
  simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  simpa [Finset.sum_ite_eq, hj] using hc

theorem zero_is_independent_derivations_valuations_frobenius (j : ℕ) : T.cyclic_vector_property_cartan_subalgebra_spectral j 0 := fun s x => by simp

theorem independent_add {j : ℕ} {f g : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (hg : T.cyclic_vector_property_cartan_subalgebra_spectral j g) : T.cyclic_vector_property_cartan_subalgebra_spectral j (f + g) :=
  fun s x => by
    have h1 : T.ev (s • x) f = s.1 ^ j * T.ev x f := hf s x
    have h2 : T.ev (s • x) g = s.1 ^ j * T.ev x g := hg s x
    show T.ev (s • x) (f + g) = s.1 ^ j * T.ev x (f + g)
    rw [map_add, map_add, h1, h2]; ring

theorem independent_neg {j : ℕ} {f : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f) : T.cyclic_vector_property_cartan_subalgebra_spectral j (-f) :=
  fun s x => by
    have h1 : T.ev (s • x) f = s.1 ^ j * T.ev x f := hf s x
    show T.ev (s • x) (-f) = s.1 ^ j * T.ev x (-f)
    rw [map_neg, map_neg, h1]; ring

theorem independent_sub {j : ℕ} {f g : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (hg : T.cyclic_vector_property_cartan_subalgebra_spectral j g) : T.cyclic_vector_property_cartan_subalgebra_spectral j (f - g) := by
  rw [sub_eq_add_neg]; exact independent_add T hf (independent_neg T hg)

theorem valuation_mul_derivations_valuations_frobenius {j l : ℕ} {f g : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (hg : T.cyclic_vector_property_cartan_subalgebra_spectral l g) : T.cyclic_vector_property_cartan_subalgebra_spectral (j + l) (f * g) :=
  fun s x => by
    have h1 : T.ev (s • x) f = s.1 ^ j * T.ev x f := hf s x
    have h2 : T.ev (s • x) g = s.1 ^ l * T.ev x g := hg s x
    show T.ev (s • x) (f * g) = s.1 ^ (j + l) * T.ev x (f * g)
    rw [map_mul, map_mul, h1, h2]; ring

theorem valuation_one_derivations_valuations_frobenius : T.cyclic_vector_property_cartan_subalgebra_spectral 0 1 := fun s x => by simp

theorem valuation_algebraMap (b : algebraic_closure_Q_in_C) : T.cyclic_vector_property_cartan_subalgebra_spectral 0 (algebraMap algebraic_closure_Q_in_C T.R b) := fun s x => by simp

noncomputable def valuation_degree (f : T.R) : ℕ := Classical.choose (T.to_onnf_abbrev f)
noncomputable def valuation_component_derivations_valuations_frobenius (f : T.R) : ℕ → T.R := Classical.choose (Classical.choose_spec (T.to_onnf_abbrev f))
noncomputable def valuation_coeff_derivations_valuations_frobenius (j : ℕ) (f : T.R) : T.R := if j < valuation_degree T f then valuation_component_derivations_valuations_frobenius T f j else 0

theorem valuation_component_satisfies_bound (f : T.R) (j : ℕ) : T.cyclic_vector_property_cartan_subalgebra_spectral j (valuation_component_derivations_valuations_frobenius T f j) :=
  (Classical.choose_spec (Classical.choose_spec (T.to_onnf_abbrev f))).1 j

theorem valuation_finite_sum_derivations_valuations_frobenius (f : T.R) : f = ∑ j ∈ Finset.range (valuation_degree T f), valuation_component_derivations_valuations_frobenius T f j :=
  (Classical.choose_spec (Classical.choose_spec (T.to_onnf_abbrev f))).2

theorem valuation_coeff_satisfies_bound (j : ℕ) (f : T.R) : T.cyclic_vector_property_cartan_subalgebra_spectral j (valuation_coeff_derivations_valuations_frobenius T j f) := by
  unfold valuation_coeff_derivations_valuations_frobenius; split_ifs
  · exact valuation_component_satisfies_bound T f j
  · exact zero_is_independent_derivations_valuations_frobenius T j

theorem valuation_coeff_zero_beyond_degree (j : ℕ) (f : T.R) (h : valuation_degree T f ≤ j) : valuation_coeff_derivations_valuations_frobenius T j f = 0 := by
  unfold valuation_coeff_derivations_valuations_frobenius; rw [if_neg (by omega)]

theorem sum_range_truncation (u : ℕ → T.R) (n L : ℕ) (scaled_bound_lower : n ≤ L) (hu : ∀ j, n ≤ j → u j = 0) :
    ∑ j ∈ Finset.range L, u j = ∑ j ∈ Finset.range n, u j := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.2 scaled_bound_lower)
  intro j _ hj
  exact hu j (by simpa using hj)

theorem valuation_coeff_finite_sum (f : T.R) : f = ∑ j ∈ Finset.range (valuation_degree T f), valuation_coeff_derivations_valuations_frobenius T j f := by
  conv_lhs => rw [valuation_finite_sum_derivations_valuations_frobenius T f]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  unfold valuation_coeff_derivations_valuations_frobenius; rw [if_pos (Finset.mem_range.1 hj)]

theorem valuation_coeff_unique (f : T.R) (h : ℕ → T.R) (M : ℕ) (hh : ∀ j, T.cyclic_vector_property_cartan_subalgebra_spectral j (h j))
    (hM : ∀ j, M ≤ j → h j = 0) (hf : f = ∑ j ∈ Finset.range M, h j) (j : ℕ) :
    valuation_coeff_derivations_valuations_frobenius T j f = h j := by
  by_cases hj : j < valuation_degree T f + M
  · have hs : ∑ i ∈ Finset.range (valuation_degree T f + M), (valuation_coeff_derivations_valuations_frobenius T i f - h i) = 0 := by
      rw [Finset.sum_sub_distrib,
        sum_range_truncation T _ (valuation_degree T f) _ (by omega) (fun i hi => valuation_coeff_zero_beyond_degree T i f hi),
        sum_range_truncation T _ M _ (by omega) hM, ← valuation_coeff_finite_sum T f, ← hf, sub_self]
    exact sub_eq_zero.1 (independent_sum_zero_implies_each_zero T (fun i => valuation_coeff_derivations_valuations_frobenius T i f - h i) _
      (fun i => independent_sub T (valuation_coeff_satisfies_bound T i f) (hh i)) hs j hj)
  · rw [valuation_coeff_zero_beyond_degree T j f (by omega), hM j (by omega)]

theorem valuation_coeff_single_element (d : ℕ) (e : T.R) (he : T.cyclic_vector_property_cartan_subalgebra_spectral d e) (j : ℕ) :
    valuation_coeff_derivations_valuations_frobenius T j e = if j = d then e else 0 := by
  refine valuation_coeff_unique T e (fun j => if j = d then e else 0) (d + 1) (fun j => ?_) (fun j hj => ?_) ?_ j
  · split_ifs with h
    · subst h; exact he
    · exact zero_is_independent_derivations_valuations_frobenius T j
  · rw [if_neg (by omega)]
  · rw [Finset.sum_ite_eq' (Finset.range (d + 1)) d, if_pos (Finset.mem_range.2 (by omega))]

theorem valuation_coeff_zero_derivations_valuations_frobenius (j : ℕ) : valuation_coeff_derivations_valuations_frobenius T j 0 = 0 := by
  rw [valuation_coeff_single_element T 0 0 (zero_is_independent_derivations_valuations_frobenius T 0) j]; split_ifs <;> rfl

theorem valuation_coeff_add_derivations_valuations_frobenius (f g : T.R) (j : ℕ) : valuation_coeff_derivations_valuations_frobenius T j (f + g) = valuation_coeff_derivations_valuations_frobenius T j f + valuation_coeff_derivations_valuations_frobenius T j g := by
  refine valuation_coeff_unique T (f + g) (fun j => valuation_coeff_derivations_valuations_frobenius T j f + valuation_coeff_derivations_valuations_frobenius T j g) (valuation_degree T f + valuation_degree T g)
    (fun j => independent_add T (valuation_coeff_satisfies_bound T j f) (valuation_coeff_satisfies_bound T j g)) (fun j hj => ?_) ?_ j
  · rw [valuation_coeff_zero_beyond_degree T j f (by omega), valuation_coeff_zero_beyond_degree T j g (by omega), add_zero]
  · rw [Finset.sum_add_distrib,
      sum_range_truncation T _ (valuation_degree T f) _ (by omega) (fun i hi => valuation_coeff_zero_beyond_degree T i f hi),
      sum_range_truncation T _ (valuation_degree T g) _ (by omega) (fun i hi => valuation_coeff_zero_beyond_degree T i g hi),
      ← valuation_coeff_finite_sum T f, ← valuation_coeff_finite_sum T g]

theorem coeff_neg_derivations_valuations_frobenius (f : T.R) (j : ℕ) : valuation_coeff_derivations_valuations_frobenius T j (-f) = -valuation_coeff_derivations_valuations_frobenius T j f := by
  have h := valuation_coeff_add_derivations_valuations_frobenius T f (-f) j
  rw [add_neg_cancel, valuation_coeff_zero_derivations_valuations_frobenius] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem coeff_sub_derivations_valuations_frobenius (f g : T.R) (j : ℕ) : valuation_coeff_derivations_valuations_frobenius T j (f - g) = valuation_coeff_derivations_valuations_frobenius T j f - valuation_coeff_derivations_valuations_frobenius T j g := by
  rw [sub_eq_add_neg, valuation_coeff_add_derivations_valuations_frobenius, coeff_neg_derivations_valuations_frobenius, ← sub_eq_add_neg]

theorem coeff_mul_by_valued_element (d : ℕ) (e : T.R) (he : T.cyclic_vector_property_cartan_subalgebra_spectral d e) (f : T.R) (j : ℕ) :
    valuation_coeff_derivations_valuations_frobenius T j (e * f) = if d ≤ j then e * valuation_coeff_derivations_valuations_frobenius T (j - d) f else 0 := by
  refine valuation_coeff_unique T (e * f) (fun j => if d ≤ j then e * valuation_coeff_derivations_valuations_frobenius T (j - d) f else 0)
    (d + valuation_degree T f) (fun j => ?_) (fun j hj => ?_) ?_ j
  · split_ifs with h
    · have := valuation_mul_derivations_valuations_frobenius T he (valuation_coeff_satisfies_bound T (j - d) f)
      rwa [Nat.add_sub_cancel' h] at this
    · exact zero_is_independent_derivations_valuations_frobenius T j
  · split_ifs with h
    · rw [valuation_coeff_zero_beyond_degree T (j - d) f (by omega), mul_zero]
    · rfl
  · rw [Finset.sum_range_add]
    have h1 : ∑ x ∈ Finset.range d, (if d ≤ x then e * valuation_coeff_derivations_valuations_frobenius T (x - d) f else 0) = 0 :=
      Finset.sum_eq_zero (fun x hx => if_neg (by simp at hx; omega))
    have h2 : ∀ x, (if d ≤ d + x then e * valuation_coeff_derivations_valuations_frobenius T (d + x - d) f else 0) = e * valuation_coeff_derivations_valuations_frobenius T x f :=
      fun x => by rw [if_pos (by omega), Nat.add_sub_cancel_left]
    rw [h1, zero_add, Finset.sum_congr rfl (fun x _ => h2 x), ← Finset.mul_sum, ← valuation_coeff_finite_sum T f]

theorem coeff_mem_subring_closure (G : Set T.R) (hG : ∀ g ∈ G, ∃ d, T.cyclic_vector_property_cartan_subalgebra_spectral d g) (f : T.R)
    (hf : f ∈ Subring.closure G) (j : ℕ) : valuation_coeff_derivations_valuations_frobenius T j f ∈ Subring.closure G := by
  rw [Subring.mem_closure_iff] at hf
  revert j
  induction hf using AddSubgroup.closure_induction with
  | mem y hy =>
    induction hy using Submonoid.closure_induction_left with
    | one =>
      intro j
      rw [valuation_coeff_single_element T 0 1 (valuation_one_derivations_valuations_frobenius T) j]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    | mul_left g hg y hy ih =>
      intro j
      obtain ⟨d, hd⟩ := hG g hg
      rw [coeff_mul_by_valued_element T d g hd y j]
      split_ifs
      · exact mul_mem (Subring.subset_closure hg) (ih (j - d))
      · exact zero_mem _
  | zero => intro j; rw [valuation_coeff_zero_derivations_valuations_frobenius]; exact zero_mem _
  | add x y hx hy ihx ihy => intro j; rw [valuation_coeff_add_derivations_valuations_frobenius]; exact add_mem (ihx j) (ihy j)
  | neg x hx ih => intro j; rw [coeff_neg_derivations_valuations_frobenius]; exact neg_mem (ih j)

end filtered_subalgebra_def

section sub_fin_succ
variable {T : structure_equiv_lift} (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ)

theorem coeff_mem_integral_closure (a : m.A V ⊤) (j : ℕ) : valuation_coeff_derivations_valuations_frobenius T j a.1 ∈ m.A V ⊤ := by
  refine coeff_mem_subring_closure T ((T.ring_hom_agreement_on_vanishing_elements V ⊤ : Set T.R) ∪ Set.range m.z) ?_ a.1 a.2 j
  rintro g (hg | ⟨i, rfl⟩)
  · obtain ⟨b, -, rfl⟩ := Subring.mem_map.1 hg
    exact ⟨0, valuation_algebraMap T b⟩
  · exact ⟨1, m.integer_matrix_one i⟩

theorem coeff_preserves_integral_dependence (w : m.A V ⊤) (hw : w ∈ m.closure_transfer_across_spans V ⊤) (j : ℕ) :
    ∃ u ∈ m.closure_transfer_across_spans V ⊤, u.1 = valuation_coeff_derivations_valuations_frobenius T j w.1 := by
  suffices H : ∀ c : m.A V ⊤, ∀ j, ∃ u ∈ m.closure_transfer_across_spans V ⊤, u.1 = valuation_coeff_derivations_valuations_frobenius T j (c.1 * w.1) by
    simpa using H 1 j
  have hw' : w ∈ Submodule.span (m.A V ⊤)
      {a : m.A V ⊤ | ∃ b : algebraic_closure_Q_in_C, V.valuation (b : ℂ) < 1 ∧ a.1 = algebraMap algebraic_closure_Q_in_C T.R b} := hw
  clear hw
  induction hw' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, hxb⟩ := hx
    intro c j
    have hx' : x ∈ m.closure_transfer_across_spans V ⊤ := Ideal.subset_span ⟨b, hb, hxb⟩
    refine ⟨⟨valuation_coeff_derivations_valuations_frobenius T j c.1, coeff_mem_integral_closure m V c j⟩ * x, Ideal.mul_mem_left _ _ hx', ?_⟩
    rw [mul_comm c.1 x.1, hxb, coeff_mul_by_valued_element T 0 _ (valuation_algebraMap T b), if_pos (Nat.zero_le _),
      Nat.sub_zero, ← hxb, mul_comm]
    rfl
  | zero => intro c j; exact ⟨0, zero_mem _, by simp [valuation_coeff_zero_derivations_valuations_frobenius]⟩
  | add x y hx hy ihx ihy =>
    intro c j
    obtain ⟨u₁, h₁, e₁⟩ := ihx c j
    obtain ⟨sum_problem_instance_parameters, h₂, e₂⟩ := ihy c j
    exact ⟨u₁ + sum_problem_instance_parameters, add_mem h₁ h₂, by simp only [AddMemClass.coe_add, mul_add, valuation_coeff_add_derivations_valuations_frobenius, e₁, e₂]⟩
  | smul c' x hx ih =>
    intro c j
    obtain ⟨u, hu, e⟩ := ih (c * c') j
    exact ⟨u, hu, by rw [e]; simp only [smul_eq_mul, MulMemClass.coe_mul, mul_assoc]⟩

theorem lift_integral_element_via_valuation {κ : Type} [Field κ] (r : m.A V ⊤ →+* κ) (hr : divisibility_structure r) (d : ℕ) (D : m.A V ⊤)
    (hD : T.cyclic_vector_property_cartan_subalgebra_spectral d D.1) (j : ℕ) (b : κ) (hb : hat_map_def r j b) (c : m.A V ⊤) (hc : r D * b = r c) :
    ∃ a : m.A V ⊤, T.cyclic_vector_property_cartan_subalgebra_spectral (d + j) a.1 ∧ r D * b = r a := by
  obtain ⟨d₀, a₁, a₂, h1, h2, left_factor_ne_zero, hba⟩ := hb
  have hw : c * a₂ - D * a₁ ∈ m.closure_transfer_across_spans V ⊤ := by
    rw [← hr.1]
    rw [map_sub, map_mul, map_mul, ← hc, ← hba]; ring
  obtain ⟨u, hu, h_u_fourth_bound⟩ := coeff_preserves_integral_dependence m V _ hw (d + j + d₀)
  refine ⟨⟨valuation_coeff_derivations_valuations_frobenius T (d + j) c.1, coeff_mem_integral_closure m V c _⟩, valuation_coeff_satisfies_bound T _ _, ?_⟩
  have algebra_map_prod : T.cyclic_vector_property_cartan_subalgebra_spectral (d + j + d₀) (D.1 * a₁.1) := by
    have := valuation_mul_derivations_valuations_frobenius T hD h1
    rwa [show d + (d₀ + j) = d + j + d₀ by ring] at this
  have e : valuation_coeff_derivations_valuations_frobenius T (d + j + d₀) (c * a₂ - D * a₁).1 = valuation_coeff_derivations_valuations_frobenius T (d + j) c.1 * a₂.1 - D.1 * a₁.1 := by
    rw [show (c * a₂ - D * a₁).1 = a₂.1 * c.1 - D.1 * a₁.1 by push_cast; ring, coeff_sub_derivations_valuations_frobenius,
      coeff_mul_by_valued_element T d₀ a₂.1 h2 c.1, if_pos (by omega), Nat.add_sub_cancel,
      valuation_coeff_single_element T _ _ algebra_map_prod, if_pos rfl]
    ring
  have hr0 : r u = 0 := (hr.1 u).2 hu
  have hu' : u = ⟨valuation_coeff_derivations_valuations_frobenius T (d + j) c.1, coeff_mem_integral_closure m V c _⟩ * a₂ - D * a₁ :=
    Subtype.ext (h_u_fourth_bound.trans (e.trans rfl))
  rw [hu', map_sub, map_mul, map_mul, sub_eq_zero] at hr0
  have h3 : (r D * b) * r a₂ = r ⟨valuation_coeff_derivations_valuations_frobenius T (d + j) c.1, coeff_mem_integral_closure m V c _⟩ * r a₂ := by
    rw [hr0, mul_assoc, hba]
  exact mul_right_cancel₀ left_factor_ne_zero h3

end sub_fin_succ

def valuation_lift_property : Prop := ∀ (T : structure_equiv_lift) (m : T.main_structure_graded_algebra_evaluation_complex) K π s, m.filtration_submodule_set K → ∃ (d : ℕ) (D : T.R), T.cyclic_vector_property_cartan_subalgebra_spectral d D ∧
  ∀ K' V p, K ≤ K' → m.filtration_submodule_set K' → m.good_function_structure_probabilistic_independence_bounds V K' π s p → ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), divisibility_structure r →
    ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧ ∀ b, r.IsIntegralElem b → ∃ c : m.A V ⊤, r D' * b = r c

theorem valuation_lift_implies_main (h : valuation_lift_property) : bounded_degree_integrality := by
  intro T m K π s hK
  obtain ⟨d, D, hD, H⟩ := h T m K π s hK
  refine ⟨d, D, hD, fun K' V p hKK' hK' hg κ _ r hr => ?_⟩
  obtain ⟨D', hD', kernel_nonzero, hc⟩ := H K' V p hKK' hK' hg κ r hr
  refine ⟨D', hD', kernel_nonzero, fun j b hb hint => ?_⟩
  obtain ⟨c, hc'⟩ := hc b hint
  exact lift_integral_element_via_valuation m V r hr d D' (by rw [hD']; exact hD) j b hb c hc'

section euler
open Polynomial
open scoped Pointwise

theorem separable_derivative_clears_integral_element {R₀ κ : Type} [CommRing R₀] [IsDomain R₀] [IsIntegrallyClosed R₀] [Field κ]
    [Algebra R₀ κ] (hinj : Function.Injective (algebraMap R₀ κ)) (θ : κ) (G : R₀[X]) (hG : G.Monic)
    (h_good_set_prop : aeval θ G = 0) (hG' : aeval θ (derivative G) ≠ 0)
    (hgen : ∀ y : κ, ∃ u ∈ Algebra.adjoin R₀ {θ}, ∃ v ∈ Algebra.adjoin R₀ {θ}, v ≠ 0 ∧ y * v = u)
    (b : κ) (hb : IsIntegral R₀ b) : aeval θ (derivative G) * b ∈ Algebra.adjoin R₀ {θ} := by
  have : FaithfulSMul R₀ κ := (faithfulSMul_iff_algebraMap_injective R₀ κ).2 hinj
  letI : Algebra (FractionRing R₀) κ := FractionRing.liftAlgebra R₀ κ
  haveI : IsScalarTower R₀ (FractionRing R₀) κ := FractionRing.isScalarTower_liftAlgebra R₀ κ
  have hθ : IsIntegral R₀ θ := ⟨G, hG, h_good_set_prop⟩
  obtain ⟨H, hH⟩ := minpoly.isIntegrallyClosed_dvd hθ h_good_set_prop
  have omega1_relation : aeval θ (minpoly R₀ θ) = 0 := minpoly.aeval R₀ θ
  have homogeneous_poly_deriv_at_zero : aeval θ (derivative G) = aeval θ (derivative (minpoly R₀ θ)) * aeval θ H := by
    rw [hH, derivative_mul, map_add, map_mul, map_mul, omega1_relation, zero_mul, add_zero]
  have hM' : aeval θ (derivative (minpoly R₀ θ)) ≠ 0 := by
    intro h; apply hG'; rw [homogeneous_poly_deriv_at_zero, h, zero_mul]
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : aeval θ (derivative (minpoly (FractionRing R₀) θ)) = aeval θ (derivative (minpoly R₀ θ)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' (FractionRing R₀) hθ, derivative_map,
      aeval_map_algebraMap]
  have h_theta_nonneg : IsIntegral (FractionRing R₀) θ := hθ.tower_top
  have htop : Algebra.adjoin (FractionRing R₀) {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_theta_nonneg.isAlgebraic, eq_top_iff]
    intro y _
    obtain ⟨u, hu, v, boolean_component_weight, cons_le_sum_pairs, hyv⟩ := hgen y
    have hle : Algebra.adjoin R₀ {θ} ≤
        (IntermediateField.adjoin (FractionRing R₀) {θ}).toSubalgebra.restrictScalars R₀ := by
      rw [Algebra.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff.1 hz]
      exact IntermediateField.mem_adjoin_simple_self (FractionRing R₀) θ
    have hy : y = u * v⁻¹ := by rw [← hyv, mul_assoc, mul_inv_cancel₀ cons_le_sum_pairs, mul_one]
    rw [hy]
    exact (IntermediateField.adjoin (FractionRing R₀) {θ}).mul_mem (hle hu)
      ((IntermediateField.adjoin (FractionRing R₀) {θ}).inv_mem (hle boolean_component_weight))
  have adjoin_theta_eq_top : IntermediateField.adjoin (FractionRing R₀) {θ} = ⊤ := by
    rw [← IntermediateField.toSubalgebra_inj, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_theta_nonneg.isAlgebraic,
      htop, IntermediateField.top_toSubalgebra]
  haveI : FiniteDimensional (FractionRing R₀) κ := by
    have h1 := IntermediateField.adjoin.finiteDimensional h_theta_nonneg
    rw [adjoin_theta_eq_top] at h1
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have theta_separable : IsSeparable (FractionRing R₀) θ := by
    apply (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible h_theta_nonneg)).2
    intro h0
    apply hM'
    rw [← derivation_mul_valuation_bound_valuation_quadratic_form_bounds, h0, map_zero]
  haveI : Algebra.IsSeparable (FractionRing R₀) κ := by
    haveI h2 := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (FractionRing R₀) κ).2 theta_separable
    refine ⟨fun y => ?_⟩
    have hy : y ∈ IntermediateField.adjoin (FractionRing R₀) {θ} := by rw [adjoin_theta_eq_top]; trivial
    have h3 := Algebra.IsSeparable.isSeparable (FractionRing R₀) (⟨y, hy⟩ : IntermediateField.adjoin (FractionRing R₀) {θ})
    unfold IsSeparable at h3 ⊢
    rwa [IntermediateField.minpoly_eq] at h3
  have key := traceForm_dualSubmodule_adjoin R₀ (FractionRing R₀) htop hθ
  have h_monomial_exists : b ∈ (Algebra.traceForm (FractionRing R₀) κ).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin R₀ {θ})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    have hint : IsIntegral R₀ (b * a) := hb.mul (adjoin_le_integralClosure hθ ha)
    have pred_trace := Algebra.isIntegral_trace (L := FractionRing R₀) hint
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 pred_trace
    rw [Submodule.mem_one]
    exact ⟨c, by rw [hc, Algebra.traceForm_apply]⟩
  rw [key] at h_monomial_exists
  obtain ⟨a, ha, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 h_monomial_exists
  have e : aeval θ (derivative G) *
      ((aeval θ (derivative (minpoly (FractionRing R₀) θ)))⁻¹ • a) = aeval θ H * a := by
    rw [derivation_mul_valuation_bound_valuation_quadratic_form_bounds, smul_eq_mul, homogeneous_poly_deriv_at_zero]
    field_simp
  rw [e]
  exact Subalgebra.mul_mem _ (Polynomial.aeval_mem_adjoin_singleton R₀ θ) ha

end euler

end almost_complex_lattice_automorphic.derivations_valuations_frobenius
