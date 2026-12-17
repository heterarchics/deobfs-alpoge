module
public import Proofs.witt_vector_coefficients_2

@[expose] public section

noncomputable section

open NumberField Module diophantine_approximation_height_bounds
open bounded_height_framework.height_bound_monomial_system (discr_log_bound_height_bound_monomial_system)

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section conjunction_2

variable {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime] {ζ : Type} {e : ζ → A}

private def has_growth_bound_linear_recurrence_and_polynomial_bounds (p : ℕ) [Fact p.Prime] (e : ζ → A) (γ : ℝ) (r : witt_vector_product_type p A) : Prop :=
  ∃ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ζ => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ,
    ∀ y : witt_vector_ring_hom p A, r y = ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ζ => 2) (fun i => y (e i)) R

private theorem has_growth_bound_linear_recurrence_and_polynomial_bounds.mono {γ γ' : ℝ} {r : witt_vector_product_type p A} (h : has_growth_bound_linear_recurrence_and_polynomial_bounds p e γ r) (hγ : γ ≤ γ') :
    has_growth_bound_linear_recurrence_and_polynomial_bounds p e γ' r := by
  obtain ⟨R, hR, hr⟩ := h
  exact ⟨R, mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hR a ha).trans hγ, hr⟩

private theorem has_growth_bound_linear_recurrence_and_polynomial_bounds.mul {γ γ' : ℝ} {r s : witt_vector_product_type p A} (hr : has_growth_bound_linear_recurrence_and_polynomial_bounds p e γ r) (hs : has_growth_bound_linear_recurrence_and_polynomial_bounds p e γ' s) :
    has_growth_bound_linear_recurrence_and_polynomial_bounds p e (γ + γ') (r * s) := by
  obtain ⟨R, hR, hr⟩ := hr
  obtain ⟨S, hS, hs⟩ := hs
  exact ⟨R * S, mul_mem_valuation_set_graded_ideal_witt_constructions_2 hR hS, fun y => by rw [Pi.mul_apply, hr, hs, map_mul]⟩

private theorem growth_bound_of_one : has_growth_bound_linear_recurrence_and_polynomial_bounds p e 0 1 :=
  ⟨1, by simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ζ => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 0)) 0,
    fun y => by simp⟩

private def differential_operator_module_map_teichmuller (i : ζ) (j : ℕ) (hj : j < 2) : tree_node_tree_pullback_submodule fun _ : ζ => 2 := ⟨(i, j), hj⟩

private theorem coefficient_growth_bound_linear_recurrence_and_polynomial_bounds (i : ζ) {j : ℕ} (hj : j < 2) :
    has_growth_bound_linear_recurrence_and_polynomial_bounds p e ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ 2) fun y : witt_vector_ring_hom p A => (y (e i)).coeff j := by
  refine ⟨MvPolynomial.X (differential_operator_module_map_teichmuller i j hj), mem_closed_sublevel_iff.2 fun a ha => ?_, fun y => by simp only [ev, aeval_X]; rfl⟩
  classical
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [degree_2, Finsupp.weight_single, one_smul, Pi.one_apply, one_mul]
    exact le_refl _
  · exact absurd rfl ha

private theorem product_of_coefficients_growth_bound {Z : Set A} (morphism_evaluation_at_points : Z ⊆ Set.range e) {j : ℕ} (hj : j < 2) (s : Multiset A)
    (hs : ∀ z ∈ s, z ∈ Z) :
    has_growth_bound_linear_recurrence_and_polynomial_bounds p e (s.card * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ 2))
      (s.map fun z => fun y : witt_vector_ring_hom p A => (y z).coeff j).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using (growth_bound_of_one : has_growth_bound_linear_recurrence_and_polynomial_bounds p e 0 1)
  | cons a s ih =>
    obtain ⟨i, rfl⟩ := morphism_evaluation_at_points (hs _ (Multiset.mem_cons_self _ s))
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    refine ((coefficient_growth_bound_linear_recurrence_and_polynomial_bounds i hj).mul (ih fun z hz => hs z (Multiset.mem_cons_of_mem hz))).mono (le_of_eq ?_)
    push_cast
    ring

private theorem element_growth_bound_n_over_p {Z : Set A} (morphism_evaluation_at_points : Z ⊆ Set.range e) {n : ℕ} {r : witt_vector_product_type p A}
    (hr : r ∈ witt_filter_submodule p Z n) : has_growth_bound_linear_recurrence_and_polynomial_bounds p e (n / p) r := by
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨s, t, hs, ht, hn, rfl⟩ := hr
    have h0 : (⇑(lift_to_power_ring p) : A → witt_vector_product_type p A) = fun z y => (y z).coeff 0 := by
      funext z y
      simp
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hn' : (s.card : ℝ) + p * t.card ≤ n := by exact_mod_cast hn
    rw [h0]
    refine ((product_of_coefficients_growth_bound morphism_evaluation_at_points (j := 0) (by norm_num) s hs).mul
      (product_of_coefficients_growth_bound morphism_evaluation_at_points (j := 1) (by norm_num) t ht)).mono ?_
    rw [le_div_iff₀ hp]
    calc _ = (s.card : ℝ) + p * t.card := by field_simp; ring
      _ ≤ n := hn'
  | zero => exact ⟨0, Submodule.zero_mem _, fun y => by simp⟩
  | add r s _ _ hr hs =>
    obtain ⟨R, hR, hr⟩ := hr
    obtain ⟨S, hS, hs⟩ := hs
    exact ⟨R + S, Submodule.add_mem _ hR hS, fun y => by rw [Pi.add_apply, hr, hs, map_add]⟩
  | smul c r _ hr =>
    obtain ⟨R, hR, hr⟩ := hr
    exact ⟨c • R, Submodule.smul_mem _ c hR, fun y => by rw [Pi.smul_apply, hr, map_smul]⟩

end conjunction_2

private def lift_to_geometric_fiber {ι A S : Type} [CommRing A] [CommRing S] {g : ι → A}
    (hg : Function.Surjective (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) (x : ι → S)
    (hx : ideal_vanishes_at_linear_recurrence_and_polynomial_bounds (RingHom.ker (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) x) : A →+* S :=
  (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom.liftOfSurjective hg
    ⟨(aeval x).toRingHom, fun q hq => RingHom.mem_ker.2 (hx q hq)⟩

private theorem lift_ring_hom_sends_generators {ι A S : Type} [CommRing A] [CommRing S] {g : ι → A}
    (hg : Function.Surjective (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) (x : ι → S)
    (hx : ideal_vanishes_at_linear_recurrence_and_polynomial_bounds (RingHom.ker (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) x) (l : ι) : lift_to_geometric_fiber hg x hx (g l) = x l := by
  have h := RingHom.liftOfSurjective_comp_apply (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom hg
    ⟨(aeval x).toRingHom, fun q hq => RingHom.mem_ker.2 (hx q hq)⟩ (X l)
  simpa [lift_to_geometric_fiber] using h

theorem adelic_bounded_product_estimate (h_intro_var_48 : main_height_bound_statement_linear_recurrence_and_polynomial_bounds) {A φ : Type} [CommRing A] [Algebra.FiniteType ℤ A]
    [Finite φ] {Z : φ → Set A} (morphism_evaluation_at_points : ∀ f, (Z f).Finite) {β : φ → A} (hβ : ∀ f, IsUnit (β f))
    (h_bound_97 : def_approximation_property_linear_recurrence_and_polynomial_bounds Z β) {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {d : ℕ}
    (hd : ∀ o, finrank ℚ (F o) = d) {J : Ω → ℝ} (t : ∀ o, A →+* F o)
    (ht' : ∀ a : A, ∃ C : ℝ, ∀ o, ht (t o a) ≤ C * max 1 (J o)) (left_kernel_of_one_minus_eps : ∀ o, 1 ≤ J o) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ (o : Ω) (a : InfinitePlace (F o) → φ) (b : FinitePlace (F o) → φ), discr_log_bound_height_bound_monomial_system (F o) ≤ ρ * J o →
      (∀ w, ∀ z ∈ Z (b w), w (t o z) ≤ 1) → (∀ v, ∀ z ∈ Z (a v), v (t o z) ≤ Real.exp (ρ * J o)) →
      logarithmic_height_sum_diophantine_approximation_framework_2 (fun f => t o (β f)) a b < δ * J o := by
  classical
  have : Fintype φ := Fintype.ofFinite φ
  obtain ⟨k, hk⟩ := h_bound_97
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ A).FG)
  let T : Finset A := s ∪ (Set.finite_iUnion morphism_evaluation_at_points).toFinset ∪ Finset.univ.image β ∪ {0}
  have h_mul_le_19 : ∀ a ∈ s, a ∈ T := fun a ha => by simp [T, ha]
  have hZT : ∀ f, ∀ a ∈ Z f, a ∈ T := fun f a ha => by
    simp only [T, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_iUnion]
    exact Or.inl (Or.inl (Or.inr ⟨f, ha⟩))
  have beta_in_t : ∀ f, β f ∈ T := fun f => by simp [T]
  have h_zero_mem_2 : (0 : A) ∈ T := by simp [T]
  have hg : Function.Surjective (aeval Subtype.val : MvPolynomial T ℤ →ₐ[ℤ] A) := by
    rw [← AlgHom.range_eq_top, aeval_range, eq_top_iff, ← hs]
    exact Algebra.adjoin_mono fun a ha => ⟨⟨a, h_mul_le_19 a ha⟩, rfl⟩
  let I : Ideal (MvPolynomial T ℤ) := RingHom.ker (aeval Subtype.val : MvPolynomial T ℤ →ₐ[ℤ] A)
  have hlift : ∀ {S : Type} [CommRing S] (x : T → S) (hx : ideal_vanishes_at_linear_recurrence_and_polynomial_bounds I x) (l : T), lift_to_geometric_fiber hg x hx l.1 = x l :=
    fun x hx l => lift_ring_hom_sends_generators hg x hx l
  let z : φ → T → T := fun f i => if (i : A) ∈ Z f then i else ⟨0, h_zero_mem_2⟩
  let β' : φ → T := fun f => ⟨β f, beta_in_t f⟩
  have h_p_adic_indep : p_adic_independence_condition_linear_recurrence_and_polynomial_bounds I z β' k := by
    intro p _ hp x₀ hx₀ _
    obtain ⟨Φ, phi_zero, hΦ⟩ := hk p hp (lift_to_geometric_fiber hg x₀ hx₀)
    choose r hr h_phi_eq_4 using hΦ
    have hrep : ∀ f, has_growth_bound_linear_recurrence_and_polynomial_bounds p (fun i => (z f i : A)) (k : ℝ) (r f) := fun f => by
      have h := element_growth_bound_n_over_p (e := fun i => (z f i : A))
        (fun a ha => ⟨⟨a, hZT f a ha⟩, by simp [z, ha]⟩) (hr f)
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
      rwa [Nat.cast_mul, mul_div_assoc, div_self hp0, mul_one] at h
    choose R hR h_size_bound_9 using hrep
    have key : ∀ x (hx : ideal_vanishes_at_linear_recurrence_and_polynomial_bounds I x) f, witt_vector_coefficient_evaluation p z β' R x f = Φ (lift_to_geometric_fiber hg x hx) := by
      intro x hx f
      have e1 : x (β' f) = lift_to_geometric_fiber hg x hx (β f) := (hlift x hx (β' f)).symm
      have e2 : (fun i => x (z f i)) = fun i => lift_to_geometric_fiber hg x hx (z f i : A) :=
        funext fun i => (hlift x hx _).symm
      show (x (β' f)).coeff 0 ^ p * ev _ _ (fun i => x (z f i)) (R f) = _
      rw [e1, e2, h_phi_eq_4 f]
      simp only [Pi.mul_apply, Pi.pow_apply, witt_coeff_zero_simp_lemma, h_size_bound_9 f]
    refine ⟨R, hR, fun f => ?_, fun x hx _ f f' => by rw [key x hx f, key x hx f']⟩
    rw [key x₀ hx₀ f]
    exact phi_zero
  choose galois_orbit_finiteness_2 hCf using ht'
  obtain ⟨ρ, hρ, h_one_le_rho⟩ := h_intro_var_48 T T φ I z β' k h_p_adic_indep d δ hδ (∑ l : T, max 0 (galois_orbit_finiteness_2 l))
  refine ⟨ρ, hρ, fun o a b h_log_d_le_e hb ha => ?_⟩
  have j_squared_eq_neg_one : 0 ≤ J o := zero_le_one.trans (left_kernel_of_one_minus_eps o)
  refine h_one_le_rho (F o) (hd o) (J o) (fun l => t o l) a b h_log_d_le_e ?_ ?_ ?_ ?_ ?_
  · intro q hq
    have h := MvPolynomial.comp_aeval_apply (f := (Subtype.val : T → A)) (t o).toIntAlgHom q
    rw [RingHom.mem_ker.1 hq, map_zero] at h
    exact h.symm
  · intro l
    calc ht (t o l) ≤ galois_orbit_finiteness_2 l * max 1 (J o) := hCf l o
      _ = galois_orbit_finiteness_2 l * J o := by rw [max_eq_right (left_kernel_of_one_minus_eps o)]
      _ ≤ max 0 (galois_orbit_finiteness_2 l) * J o := mul_le_mul_of_nonneg_right (le_max_right _ _) j_squared_eq_neg_one
      _ ≤ (∑ l : T, max 0 (galois_orbit_finiteness_2 l)) * J o := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun l : T => max 0 (galois_orbit_finiteness_2 l)) (fun _ _ => le_max_left _ _) (Finset.mem_univ l)) j_squared_eq_neg_one
  · exact fun f => ((hβ f).map (t o)).ne_zero
  · intro w i
    by_cases h : (i : A) ∈ Z (b w)
    · simpa [z, h] using hb w _ h
    · simp [z, h]
  · intro v i
    by_cases h : (i : A) ∈ Z (a v)
    · simpa [z, h] using ha v _ h
    · simpa [z, h] using (Real.exp_pos _).le

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
