import Proofs.witt_vector_filtration_poly

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)
open Fintype (card)

namespace witt_vector_coeff_sigma_weight

private theorem witt_vector_init_coeff_witt_vector_coeff_sigma_weight {p : ℕ} {R : Type} [CommRing R] (x : WittVector p R) (j i : ℕ) :
    (WittVector.init j x).coeff i = if i < j then x.coeff i else 0 := by
  simp only [WittVector.init, WittVector.select, WittVector.coeff_mk]
  split_ifs <;> rfl

private theorem witt_vector_tail_coeff {p : ℕ} {R : Type} [CommRing R] (x : WittVector p R) (j i : ℕ) :
    (WittVector.tail j x).coeff i = if j ≤ i then x.coeff i else 0 := by
  simp only [WittVector.tail, WittVector.select, WittVector.coeff_mk]
  split_ifs <;> rfl

private theorem witt_vector_add_coeff_decomp {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (Y U : WittVector p R) (j : ℕ) :
    (Y + U).coeff j = (Y + WittVector.init j U).coeff j + U.coeff j := by
  set Z := Y + WittVector.init j U with morphism_evaluation_at_points
  have h1 : Y + U = WittVector.init j Z + (WittVector.tail j Z + WittVector.tail j U) := by
    rw [← add_assoc, WittVector.init_add_tail, morphism_evaluation_at_points, add_assoc, WittVector.init_add_tail]
  have hz : ∀ x : WittVector p R, WittVector.tail j x =
      WittVector.verschiebung^[j] ((WittVector.tail j x).shift j) := fun x =>
    WittVector.eq_iterate_verschiebung fun i hi => by simp [witt_vector_tail_coeff, Nat.not_le.mpr hi]
  have hV : WittVector.tail j Z + WittVector.tail j U = WittVector.verschiebung^[j]
      ((WittVector.tail j Z).shift j + (WittVector.tail j U).shift j) := by
    rw [iterate_map_add, ← hz, ← hz]
  have hsum : ∀ i < j, (WittVector.tail j Z + WittVector.tail j U).coeff i = 0 := fun i hi => by
    rw [hV]; exact WittVector.iterate_verschiebung_coeff_eq_zero _ hi
  have hj : (WittVector.tail j Z + WittVector.tail j U).coeff j = Z.coeff j + U.coeff j := by
    have := WittVector.iterate_verschiebung_coeff
      ((WittVector.tail j Z).shift j + (WittVector.tail j U).shift j) j 0
    rw [zero_add] at this
    rw [hV, this, WittVector.add_coeff_zero, WittVector.shift_coeff, WittVector.shift_coeff,
      add_zero,
      witt_vector_tail_coeff, witt_vector_tail_coeff]
    simp only [le_refl, ↓reduceIte]
  rw [h1, WittVector.coeff_add_of_disjoint, hj, witt_vector_init_coeff_witt_vector_coeff_sigma_weight]
  · simp only [lt_irrefl, ↓reduceIte, zero_add]
  intro n
  by_cases hn : n < j
  · exact Or.inr (hsum n hn)
  · left; rw [witt_vector_init_coeff_witt_vector_coeff_sigma_weight]; simp only [hn, ↓reduceIte]

section section_name_6
variable {V K : Type} [Field K]

private theorem coeff_zero_outside_support_witt_vector_coeff_sigma_weight {s : Set V} {P : MvPolynomial V K}
    (hP : P ∈ supported K s) {b : V →₀ ℕ} {v : V} (boolean_component_weight : v ∉ s) (hb : b v ≠ 0) : P.coeff b = 0 := by
  by_contra h
  rw [mem_supported] at hP
  exact boolean_component_weight (hP ((mem_vars_iff_mem_support v).mpr
    ⟨b, mem_support_iff.mpr h, Finsupp.mem_support_iff.mpr hb⟩))

private theorem coeff_power_times_poly_at_v {s : Set V} {v : V} (boolean_component_weight : v ∉ s) {h P : MvPolynomial V K}
    (hh : h ∈ supported K s) (hP : P ∈ supported K s) {i k : ℕ} (hik : i ≤ k) {b' : V →₀ ℕ}
    (hb' : b' v = 0) :
    ((X v + h) ^ i * P).coeff (b' + Finsupp.single v k) = if i = k then P.coeff b' else 0 := by
  rw [add_pow, Finset.sum_mul, coeff_sum]
  have log_height_bound : ∀ r ∈ Finset.range (i + 1),
      (X v ^ r * h ^ (i - r) * (i.choose r : MvPolynomial V K) * P).coeff
        (b' + Finsupp.single v k) = if r = k then P.coeff b' else 0 := by
    intro r hr
    have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hQ : h ^ (i - r) * (i.choose r : MvPolynomial V K) * P ∈ supported K s :=
      Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hh _)
        (Subalgebra.natCast_mem _ _)) hP
    rw [show X v ^ r * h ^ (i - r) * (i.choose r : MvPolynomial V K) * P =
      X v ^ r * (h ^ (i - r) * (i.choose r : MvPolynomial V K) * P) by ring, X_pow_eq_monomial,
      coeff_monomial_mul']
    have hle : Finsupp.single v r ≤ b' + Finsupp.single v k := by
      intro u
      by_cases hu : u = v
      · subst hu; simp [hb', hri.trans hik]
      · classical
        simp [Ne.symm hu]
    simp only [hle, ↓reduceIte, one_mul]
    by_cases hrk : r = k
    · subst hrk
      have hi : i = r := le_antisymm hik hri
      subst hi
      simp
    · simp only [hrk, ↓reduceIte]
      apply coeff_zero_outside_support_witt_vector_coeff_sigma_weight hQ boolean_component_weight
      simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, hb',
        Finsupp.single_eq_same, zero_add]
      omega
  rw [Finset.sum_congr rfl log_height_bound, Finset.sum_ite_eq' (Finset.range (i + 1)) k]
  by_cases hik' : i = k
  · subst hik'; simp
  · have hk : k ∉ Finset.range (i + 1) := fun hk =>
      hik' (le_antisymm hik (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    simp only [hik', hk, ↓reduceIte]

end section_name_6

section section_context_2
variable {V K : Type} [Field K]

private def lead (f : MvPolynomial V K) (v : V) (k : ℕ) : MvPolynomial V K :=
  ∑ b ∈ f.support.filter (fun b => b v = k), monomial (b.erase v) (f.coeff b)

private theorem coeff_of_sigma_via_lead {s : Set V} {v : V} (boolean_component_weight : v ∉ s)
    (σ : MvPolynomial V K →ₐ[K] MvPolynomial V K)
    (h_supported_2 : σ (X v) - X v ∈ supported K s) {f : MvPolynomial V K}
    (hf : ∀ b ∈ f.support, ∀ c : K, σ (monomial (b.erase v) c) ∈ supported K s)
    {k : ℕ} (hk : ∀ b ∈ f.support, b v ≤ k) {b' : V →₀ ℕ} (hb' : b' v = 0) :
    (σ f).coeff (b' + Finsupp.single v k) = (σ (lead f v k)).coeff b' := by
  classical
  have hmono : ∀ (b : V →₀ ℕ) (c : K), σ (monomial b c) =
      (X v + (σ (X v) - X v)) ^ b v * σ (monomial (b.erase v) c) := by
    intro b c
    rw [add_sub_cancel, ← map_pow, ← map_mul, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      Finsupp.single_add_erase]
  conv_lhs => rw [f.as_sum, map_sum]
  rw [coeff_sum, lead, map_sum, coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hmono, coeff_power_times_poly_at_v boolean_component_weight h_supported_2 (hf b hb _) (hk b hb) hb']

private theorem sigma_preserves_weight_support (key : V → ℕ) (σ : MvPolynomial V K →ₐ[K] MvPolynomial V K)
    (hσ : ∀ u, σ (X u) - X u ∈ supported K {w | key w < key u}) (t : ℕ) {P : MvPolynomial V K}
    (hP : P ∈ supported K {w | key w < t}) : σ P ∈ supported K {w | key w < t} := by
  rw [supported_eq_adjoin_X] at hP
  have : (Algebra.adjoin K (X '' {w | key w < t})).map σ ≤ supported K {w | key w < t} := by
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have h1 : σ (X u) = X u + (σ (X u) - X u) := by ring
    rw [h1]
    refine Subalgebra.add_mem _ (X_mem_supported.mpr hu) ?_
    exact supported_mono (fun w (hw : key w < key u) => lt_trans hw hu) (hσ u)
  exact this ⟨P, hP, rfl⟩

end section_context_2

section Induction
variable {V K : Type} [Field K]

private theorem finsupp_weight_add_single (ω : V → ℕ) (b : V →₀ ℕ) (v : V) (k : ℕ) :
    Finsupp.weight ω (b + Finsupp.single v k) = Finsupp.weight ω b + k * ω v := by
  rw [map_add]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem inductive_weight_bound_vanishing (key : V → ℕ) (hinj : Function.Injective key) (N : ℕ) (ω ω' : V → ℕ)
    (hω : ∀ v, N ≤ key v → ω' v = ω v) (G : Set (MvPolynomial V K →ₐ[K] MvPolynomial V K))
    (hG : ∀ σ ∈ G, ∀ u, σ (X u) - X u ∈ supported K {w | key w < key u}) (c₀ D : ℕ)
    (base : ∀ (f : MvPolynomial V K) (τ : ℕ), f ∈ supported K {w | key w < N} → c₀ < 2 * τ →
      (∀ b ∈ f.support, Finsupp.weight ω b ≤ D) →
      (∀ σ ∈ G, ∀ b ∈ (σ f).support, τ ≤ Finsupp.weight ω b) → f = 0) :
    ∀ (n : ℕ) (f : MvPolynomial V K) (τ : ℕ), f ∈ supported K {w | key w < N + n} →
      (∀ b ∈ f.support, c₀ + 2 * Finsupp.weight ω' b < 2 * τ ∧ Finsupp.weight ω b ≤ D) →
      (∀ σ ∈ G, ∀ b ∈ (σ f).support, τ ≤ Finsupp.weight ω b) → f = 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro f τ hf hb hσ
    by_cases rational_in_zmultiples_implies_zero : f = 0
    · exact rational_in_zmultiples_implies_zero
    obtain ⟨b, corollary_Q⟩ := ne_zero_iff.mp rational_in_zmultiples_implies_zero
    have b_zero_eq : b ∈ f.support := mem_support_iff.mpr corollary_Q
    exact base f τ (by simpa using hf) (by have := (hb b b_zero_eq).1; omega) (fun b h => (hb b h).2) hσ
  | succ n ih =>
    intro f τ hf hb hσ
    by_cases hex : ∃ v, key v = N + n
    swap
    · simp only [not_exists] at hex
      refine ih f τ (supported_mono (fun w (hw : key w < N + (n + 1)) => ?_) hf) hb hσ
      change key w < N + n
      have := hex w
      omega
    obtain ⟨v, boolean_component_weight⟩ := hex
    by_contra rational_in_zmultiples_implies_zero
    set s : Set V := {w | key w < N + n} with hs
    have hvs : v ∉ s := by simp [hs, boolean_component_weight]
    set k := f.support.sup (fun b => b v) with k_def
    have hk : ∀ b ∈ f.support, b v ≤ k := fun b hb => Finset.le_sup (f := fun b => b v) hb
    have h_group : ∀ σ ∈ G, σ (X v) - X v ∈ supported K s := fun σ h_sigma_diff_supported => by
      have := hG σ h_sigma_diff_supported v
      rwa [boolean_component_weight] at this
    have h_nat_degree_bound : ∀ b ∈ f.support, ∀ c : K, monomial (b.erase v) c ∈ supported K s := by
      intro b hb c
      rw [mem_supported] at hf ⊢
      intro u hu
      obtain ⟨d, hd, hud⟩ := (mem_vars_iff_mem_support u).mp hu
      have hdb : d = b.erase v := Finset.mem_singleton.mp (support_monomial_subset hd)
      rw [hdb, Finsupp.support_erase, Finset.mem_erase] at hud
      have hu1 : key u < N + (n + 1) := hf ((mem_vars_iff_mem_support u).mpr ⟨b, hb, hud.2⟩)
      have hu2 : key u ≠ N + n := fun h => hud.1 (hinj (h.trans boolean_component_weight.symm))
      change key u < N + n
      omega
    have h_supported_stable : ∀ σ ∈ G, ∀ P ∈ supported K s, σ P ∈ supported K s := fun σ h_sigma_diff_supported P hP =>
      sigma_preserves_weight_support key σ (hG σ h_sigma_diff_supported) (N + n) hP
    have lead_in_supported : lead f v k ∈ supported K s :=
      Subalgebra.sum_mem _ fun b hb => h_nat_degree_bound b (Finset.mem_filter.mp hb).1 _
    have fiber_product_construction : ∀ b' : V →₀ ℕ, b' v = 0 →
        f.coeff (b' + Finsupp.single v k) = (lead f v k).coeff b' := by
      intro b' hb'
      have := coeff_of_sigma_via_lead (σ := AlgHom.id K _) hvs (by simp) (fun b hb c => h_nat_degree_bound b hb c) hk hb'
      simpa using this
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ P ∈ supported K s, ∀ b' ∈ P.support, b' v = 0 := by
      intro P hP b' hb'
      by_contra h
      exact (mem_support_iff.mp hb') (coeff_zero_outside_support_witt_vector_coeff_sigma_weight hP hvs h)
    have kernel_nonzero : lead f v k ≠ 0 := by
      have hsupp : f.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact rational_in_zmultiples_implies_zero
      obtain ⟨index_three, corollary_Q, h_eq_sup⟩ := Finset.exists_mem_eq_sup _ hsupp (fun b => b v)
      intro h0
      have h1 := fiber_product_construction (index_three.erase v) (Finsupp.erase_same)
      rw [h0, k_def, h_eq_sup, Finsupp.erase_add_single] at h1
      exact (mem_support_iff.mp corollary_Q) (by simpa using h1)
    have h_omega_ge_half : ω' v = ω v := hω v (by omega)
    refine kernel_nonzero (ih (lead f v k) (τ - k * ω v) (by simpa [hs] using lead_in_supported) ?_ ?_)
    · intro b' hb'
      have h_zero_eq := house_zero_eq_zero_house_function_and_theta_polynomials _ lead_in_supported b' hb'
      have hB : b' + Finsupp.single v k ∈ f.support := by
        rw [mem_support_iff, fiber_product_construction b' h_zero_eq]; exact mem_support_iff.mp hb'
      have h1 := hb _ hB
      rw [finsupp_weight_add_single, finsupp_weight_add_single, h_omega_ge_half] at h1
      constructor
      · omega
      · omega
    · intro σ h_sigma_diff_supported c hc
      have hσ' := h_supported_stable σ h_sigma_diff_supported _ lead_in_supported
      have h_s_c_ne_zero := house_zero_eq_zero_house_function_and_theta_polynomials _ hσ' c hc
      have h1 := coeff_of_sigma_via_lead hvs σ (h_group σ h_sigma_diff_supported) (fun b hb c => h_supported_stable σ h_sigma_diff_supported _ (h_nat_degree_bound b hb c)) hk h_s_c_ne_zero
      have hC : c + Finsupp.single v k ∈ (σ f).support := by
        rw [mem_support_iff, h1]; exact mem_support_iff.mp hc
      have h2 := hσ σ h_sigma_diff_supported _ hC
      rw [finsupp_weight_add_single] at h2
      omega
end Induction

section Witt
variable {p : ℕ} [Fact p.Prime]

private theorem witt_vector_nat_cast_coeff_zero {R : Type} [CommRing R] (n : ℕ) :
    ((n : WittVector p R)).coeff 0 = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, WittVector.add_coeff_zero, ih, WittVector.one_coeff_zero, Nat.cast_succ]

private theorem witt_vector_add_in_subalgebra {K R : Type} [Field K] [CommRing R] [Algebra K R] (T : Subalgebra K R)
    {Y Z : WittVector p R} (hY : ∀ i, Y.coeff i ∈ T) (morphism_evaluation_at_points : ∀ i, Z.coeff i ∈ T) (i : ℕ) :
    (Y + Z).coeff i ∈ T := by
  let Y' : WittVector p T := WittVector.mk p fun i => ⟨Y.coeff i, hY i⟩
  let Z' : WittVector p T := WittVector.mk p fun i => ⟨Z.coeff i, morphism_evaluation_at_points i⟩
  have map_witt_vector_eq : WittVector.map T.val.toRingHom Y' = Y := by
    ext j; simp [Y', WittVector.map_coeff]
  have witt_map_eq_2 : WittVector.map T.val.toRingHom Z' = Z := by
    ext j; simp [Z', WittVector.map_coeff]
  rw [← map_witt_vector_eq, ← witt_map_eq_2, ← map_add, WittVector.map_coeff]
  exact (Y' + Z').coeff i |>.2

variable {K ι : Type} [Field K] {m : ℕ}

private def index_pair_zero_level (l : ι) : tree_node_tree_pullback_submodule fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

private def sigma_eval_def (a : ι → ℕ) : (computable_with_exp_bound K fun _ : ι => m + 1) →ₐ[K] computable_with_exp_bound K fun _ : ι => m + 1 :=
  ev K _ (fun l => (a l : WittVector p (computable_with_exp_bound K fun _ : ι => m + 1)) + teichm_ller_lift p _ K l)

omit [Fact p.Prime] in
private theorem witt_polynomial_coeff (l : ι) (i : ℕ) :
    (teichm_ller_lift p (fun _ : ι => m + 1) K l).coeff i =
      if h : i < m + 1 then X (⟨(l, i), h⟩ : tree_node_tree_pullback_submodule fun _ : ι => m + 1) else 0 := by
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs <;> rfl

private theorem sigma_eval_on_X (a : ι → ℕ) (u : tree_node_tree_pullback_submodule fun _ : ι => m + 1) :
    sigma_eval_def (p := p) (K := K) a (X u) =
      ((a u.1.1 : WittVector p (computable_with_exp_bound K fun _ : ι => m + 1)) + teichm_ller_lift p _ K u.1.1).coeff u.1.2 := by
  simp only [sigma_eval_def, ev]
  exact aeval_X _ _

private theorem sigma_minus_id_supported_below (a : ι → ℕ) (u : tree_node_tree_pullback_submodule fun _ : ι => m + 1) :
    sigma_eval_def (p := p) (K := K) a (X u) - X u ∈
      supported K {w : tree_node_tree_pullback_submodule fun _ : ι => m + 1 | w.1.2 < u.1.2} := by
  rcases u with ⟨⟨l, j⟩, hj⟩
  have hX := sigma_eval_on_X (p := p) (K := K) a ⟨(l, j), hj⟩
  rw [hX]
  change ((a l : WittVector p (computable_with_exp_bound K fun _ : ι => m + 1)) + teichm_ller_lift p _ K l).coeff j - X ⟨(l, j), hj⟩ ∈
    supported K {w : tree_node_tree_pullback_submodule fun _ : ι => m + 1 | w.1.2 < j}
  rw [witt_vector_add_coeff_decomp]
  convert witt_vector_add_in_subalgebra (supported K {w : tree_node_tree_pullback_submodule fun _ : ι => m + 1 | w.1.2 < j})
    (Y := (a l : WittVector p (computable_with_exp_bound K fun _ : ι => m + 1)))
    (Z := WittVector.init j (teichm_ller_lift p _ K l)) ?_ ?_ j
    using 1
  · rw [witt_polynomial_coeff, dite_eq_left_of_eq_true (eq_true hj)]
    exact add_sub_cancel_right _ _
  · intro i
    rw [← map_natCast (WittVector.map (algebraMap K (computable_with_exp_bound K fun _ : ι => m + 1))),
      WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _
  · intro i
    rw [witt_vector_init_coeff_witt_vector_coeff_sigma_weight, witt_polynomial_coeff]
    by_cases h1 : i < j
    · by_cases h2 : i < m + 1
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        exact (X_mem_supported (R := K) (s := {w : tree_node_tree_pullback_submodule fun _ : ι => m + 1 | w.1.2 < j})
          (i := ⟨(l, i), h2⟩)).mpr h1
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        exact Subalgebra.zero_mem _
    · simp only [h1, ↓reduceIte]
      exact Subalgebra.zero_mem _

private theorem sigma_eval_on_level_zero (a : ι → ℕ) (l : ι) :
    sigma_eval_def (p := p) (K := K) (m := m) a (X (index_pair_zero_level l)) = C (a l : K) + X (index_pair_zero_level l) := by
  rw [sigma_eval_on_X]
  change ((a l : WittVector p (computable_with_exp_bound K fun _ : ι => m + 1)) + teichm_ller_lift p _ K l).coeff 0 = _
  rw [WittVector.add_coeff_zero, witt_vector_nat_cast_coeff_zero, witt_polynomial_coeff,
    dite_eq_left_of_eq_true (eq_true (Nat.succ_pos m)),
    map_natCast]
  rfl

end Witt

section Base
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] [Fintype ι] {m : ℕ}

private def encode_triple_to_nat (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) : ℕ :=
  v.1.2 * card ι + (Fintype.equivFin ι v.1.1 : ℕ)

private theorem encode_triple_injective : Function.Injective (encode_triple_to_nat (ι := ι) (m := m)) := by
  rintro ⟨⟨l, j⟩, hj⟩ ⟨⟨l', j'⟩, hj'⟩ h
  simp only [encode_triple_to_nat] at h
  have hi := (Fintype.equivFin ι l).2
  have hi' := (Fintype.equivFin ι l').2
  have j_eq_j_prime : j = j' := by
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · have : (j + 1) * card ι ≤ j' * card ι := Nat.mul_le_mul_right _ hlt
      rw [add_mul, one_mul] at this
      linarith
    · exact heq
    · have : (j' + 1) * card ι ≤ j * card ι := Nat.mul_le_mul_right _ hgt
      rw [add_mul, one_mul] at this
      linarith
  subst j_eq_j_prime
  have h1 : Fintype.equivFin ι l = Fintype.equivFin ι l' := Fin.ext (by omega)
  have hl : l = l' := (Fintype.equivFin ι).injective h1
  subst hl
  rfl

private theorem small_encoded_exponent_zero {v : tree_node_tree_pullback_submodule fun _ : ι => m + 1}
    (h : encode_triple_to_nat v < card ι) :
    v.1.2 = 0 := by
  by_contra h0
  have : card ι ≤ v.1.2 * card ι := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
  simp only [encode_triple_to_nat] at h
  omega

private theorem encoded_value_upper_bound (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) : encode_triple_to_nat v < card ι + card ι * m := by
  have boolean_component_weight : v.1.2 ≤ m := Nat.lt_succ_iff.mp v.2
  have hi := (Fintype.equivFin ι v.1.1).2
  have : v.1.2 * card ι ≤ m * card ι := Nat.mul_le_mul_right _ boolean_component_weight
  simp only [encode_triple_to_nat]
  rw [mul_comm (card ι) m]
  omega

omit [Fintype ι] in
private theorem second_encoding_injective : Function.Injective (index_pair_zero_level (ι := ι) (m := m)) := by
  intro l l' h
  have := congrArg (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => v.1.1) h
  simpa [index_pair_zero_level] using this

omit [Fact p.Prime] [Fintype ι] in
private theorem finsupp_weight_degree_identity (b : ι →₀ ℕ) :
    Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) (Finsupp.mapDomain index_pair_zero_level b) =
      b.degree := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
  simp [index_pair_zero_level, Finsupp.degree_apply, Finsupp.sum]

end Base

section Main
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] [CharP K p] [Fintype ι] {m : ℕ}

private def clamped_quantized_step (B : ℕ) : Set ((computable_with_exp_bound K fun _ : ι => m + 1) →ₐ[K] computable_with_exp_bound K fun _ : ι => m + 1) :=
  {σ | ∃ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) ∧ σ = sigma_eval_def (p := p) a}

private theorem vanishing_under_bounded_endomorphisms (h_vanishing_criterion : polynomial_vanishing_criterion_witt_vector_valuation_filtration_3_3) {B d : ℕ} (d_pow_d_pos : B < p) (hB : 2 * card ι * d < B)
    (f : computable_with_exp_bound K fun _ : ι => m + 1) (τ : ℕ) (hf : f ∈ supported K {w | encode_triple_to_nat w < card ι})
    (hτ : p ^ m < 2 * τ)
    (total_coeff_degree : ∀ b ∈ f.support,
      Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m)
    (add_order_eq_n : ∀ σ ∈ clamped_quantized_step (p := p) B, ∀ b ∈ (σ f).support,
      τ ≤ Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2) b) : f = 0 := by
  classical
  have hrange : (f.vars : Set (tree_node_tree_pullback_submodule fun _ : ι => m + 1)) ⊆ Set.range (index_pair_zero_level (m := m)) := by
    intro w hw
    have hk : encode_triple_to_nat w < card ι := (mem_supported.mp hf) hw
    have h0 := small_encoded_exponent_zero hk
    refine ⟨w.1.1, ?_⟩
    rcases w with ⟨⟨l, j⟩, hj⟩
    simp only at h0
    subst h0
    rfl
  obtain ⟨g, rfl⟩ := exists_rename_eq_of_vars_subset_range f (index_pair_zero_level (m := m))
    (second_encoding_injective (ι := ι) (m := m)) hrange
  suffices hg : g = 0 by rw [hg, map_zero]
  set A : Finset K := (Finset.Icc 1 B).image (fun i : ℕ => (i : K)) with hA
  have h_card_eq_2 : A.card = B := by
    rw [hA, Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro i hi j hj hij
    have hi' : i < p := lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 d_pow_d_pos
    have hj' : j < p := lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 d_pow_d_pos
    have := (CharP.natCast_eq_natCast K p).mp hij
    exact Nat.ModEq.eq_of_lt_of_lt this hi' hj'
  refine h_vanishing_criterion K ι A (d * p ^ m) τ g ?_ ?_ ?_
  · refine Finset.sup_le fun b hb => ?_
    have hb' : Finsupp.mapDomain (index_pair_zero_level (m := m)) b ∈ (rename (index_pair_zero_level (m := m)) g).support := by
      rw [support_rename_of_injective (second_encoding_injective (ι := ι) (m := m))]
      exact Finset.mem_image_of_mem _ hb
    have := total_coeff_degree _ hb'
    rw [finsupp_weight_degree_identity] at this
    simpa [Finsupp.degree_apply, Finsupp.sum] using this
  · rw [h_card_eq_2]
    have h1 : (2 * card ι * d + 1) * p ^ m ≤ B * p ^ m := Nat.mul_le_mul_right _ hB
    have h2 : B * p ^ m < B * (2 * τ) := Nat.mul_lt_mul_of_pos_left hτ (by omega)
    have e1 : (2 * card ι * d + 1) * p ^ m = 2 * (card ι * (d * p ^ m)) + p ^ m := by ring
    have e2 : B * (2 * τ) = 2 * (B * τ) := by ring
    rw [e1] at h1
    rw [e2] at h2
    generalize card ι * (d * p ^ m) = X at *
    generalize B * p ^ m = Y at *
    generalize B * τ = Z at *
    omega
  · intro a ha b hb
    have approx_z_exists : ∀ l, ∃ i : ℕ, (1 ≤ i ∧ i ≤ B) ∧ (i : K) = a l := fun l => by
      obtain ⟨i, hi, hia⟩ := Finset.mem_image.mp (ha l)
      exact ⟨i, Finset.mem_Icc.mp hi, hia⟩
    choose a' ha' hcast using approx_z_exists
    have hcomp : (sigma_eval_def (p := p) (K := K) (m := m) a').comp (rename (index_pair_zero_level (m := m))) =
        (rename (index_pair_zero_level (m := m))).comp (aeval fun l => C (a l) + X l) := by
      apply MvPolynomial.algHom_ext
      intro l
      simp only [AlgHom.comp_apply, rename_X, aeval_X, map_add, algHom_C, sigma_eval_on_level_zero,
        hcast]
      rfl
    have hmem : Finsupp.mapDomain (index_pair_zero_level (m := m)) b ∈
        (sigma_eval_def (p := p) (K := K) (m := m) a' (rename (index_pair_zero_level (m := m)) g)).support := by
      have := congrArg (fun φ => φ g) hcomp
      simp only [AlgHom.comp_apply] at this
      rw [this, support_rename_of_injective (second_encoding_injective (ι := ι) (m := m))]
      exact Finset.mem_image_of_mem _ hb
    have := add_order_eq_n _ ⟨a', ha', rfl⟩ _ hmem
    rwa [finsupp_weight_degree_identity] at this

end Main

end witt_vector_coeff_sigma_weight

open witt_vector_coeff_sigma_weight in
theorem polynomial_vanishing_criterion_result : witt_vector_coeff_sigma_weight := by
  intro h_vanishing_criterion p _ m B d K ι _ _ _ f d_pow_d_pos hB hf add_order_eq_n
  classical
  refine inductive_weight_bound_vanishing (encode_triple_to_nat (ι := ι) (m := m)) encode_triple_injective (card ι)
    (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => p ^ v.1.2)
    (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => if v.1.2 = 0 then 0 else p ^ v.1.2) ?_ (clamped_quantized_step (p := p) B) ?_
    (p ^ m) (d * p ^ m) ?_ (card ι * m) f (p ^ m) ?_ ?_ ?_
  · intro v boolean_component_weight
    have : v.1.2 ≠ 0 := fun h0 => by
      simp only [encode_triple_to_nat, h0, zero_mul, zero_add] at boolean_component_weight
      exact absurd boolean_component_weight (not_le.mpr (Fintype.equivFin ι v.1.1).2)
    simp [this]
  · rintro σ ⟨a, -, rfl⟩ u
    refine supported_mono ?_ (sigma_minus_id_supported_below a u)
    intro w hw
    change w.1.2 < u.1.2 at hw
    change encode_triple_to_nat w < encode_triple_to_nat u
    have hi := (Fintype.equivFin ι w.1.1).2
    have h1 : (w.1.2 + 1) * card ι ≤ u.1.2 * card ι := Nat.mul_le_mul_right _ hw
    rw [add_mul, one_mul] at h1
    unfold encode_triple_to_nat
    omega
  · intro g τ hg hτ total_coeff_degree hg'
    exact vanishing_under_bounded_endomorphisms h_vanishing_criterion d_pow_d_pos hB g τ hg hτ total_coeff_degree hg'
  · rw [mem_supported]
    intro w _
    exact encoded_value_upper_bound w
  · intro b hb
    obtain ⟨h1, h2⟩ := hf b hb
    refine ⟨?_, h2⟩
    have hle :
        Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => if v.1.2 = 0 then 0 else p ^ v.1.2) b ≤
        Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) b := by
      rw [Finsupp.weight_apply, Finsupp.weight_apply]
      refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
      split_ifs with h
      · exact Nat.zero_le _
      · exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)
    omega
  · rintro σ ⟨a, ha, rfl⟩ c hc
    exact add_order_eq_n a ha c hc

end bounded_height_framework.witt_vector_valuation_filtration
