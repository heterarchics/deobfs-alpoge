module
public import Proofs.witt_vector_jacobian

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open bounded_height_framework.height_bound_implications.Core (matrix_system_scalar)
open bounded_height_framework.height_bound_implications.rational_point_def (local_chart_data_theta_series_lie_algebra)

section weighted_homogeneous_support_condition
variable {p : ℕ} {m : ℕ} {κ S : Type} [CommRing S]

private lemma weighted_homogeneous_support_condition.mul {a b : ℕ} {P P' : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1} (hP : weighted_homogeneous_support_condition p m a P)
    (hP' : weighted_homogeneous_support_condition p m b P') : weighted_homogeneous_support_condition p m (a + b) (P * P') := by
  classical
  intro c hc
  obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' hc)
  rw [map_add]
  exact Nat.add_le_add (hP c₁ h₁) (hP' c₂ h₂)

private lemma weighted_homogeneous_support_condition.pow {a : ℕ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1} (hP : weighted_homogeneous_support_condition p m a P) (n : ℕ) :
    weighted_homogeneous_support_condition p m (n * a) (P ^ n) := by
  induction n with
  | zero => intro c hc; simp
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hP

end weighted_homogeneous_support_condition

namespace weighted_degree_ideal

section Weights
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ S : Type} [CommRing S]

def weighted_degree_weighted_degree_ideal (p : ℕ) (m : ℕ) {κ : Type} (a : spanning_communicator_condition fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v : tree_node_tree_pullback_submodule fun _ : κ => m + 1 => finsupp_p_weight p m v.1.2) a

def mixed_weight_ideal (p : ℕ) (m : ℕ) (κ S : Type) [CommRing S] (w : ℕ) :
    Ideal (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1) :=
  Ideal.span ((fun a => monomial a (1 : S)) '' {a | w < weighted_degree_weighted_degree_ideal p m a})

lemma weight_function_positive_weighted_degree_ideal (v : tree_node_tree_pullback_submodule fun _ : κ => m + 1) : 0 < finsupp_p_weight p m v.1.2 := by
  have boolean_component_weight := v.2
  unfold finsupp_p_weight
  exact Nat.mul_pos (pow_pos (Nat.Prime.pos Fact.out) _) (by simp at boolean_component_weight; omega)

lemma weighted_degree_nonzero_positive {a : spanning_communicator_condition fun _ : κ => m + 1} (ha : a ≠ 0) : 0 < weighted_degree_weighted_degree_ideal p m a := by
  obtain ⟨v, boolean_component_weight⟩ := Finsupp.ne_iff.mp ha
  unfold weighted_degree_weighted_degree_ideal
  rw [Finsupp.weight_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun v => a v • finsupp_p_weight p m v.1.2)
    (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr boolean_component_weight))
  exact Nat.mul_pos (Nat.pos_of_ne_zero boolean_component_weight) (weight_function_positive_weighted_degree_ideal v)

omit [Fact p.Prime] in
lemma mem_weighted_degree_ideal_iff {w : ℕ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1} :
    P ∈ mixed_weight_ideal p m κ S w ↔ ∀ a ∈ P.support, w < weighted_degree_weighted_degree_ideal p m a := by
  unfold mixed_weight_ideal
  rw [mem_ideal_span_monomial_image]
  refine ⟨fun h a ha => ?_, fun h a ha => ⟨a, h a ha, le_rfl⟩⟩
  obtain ⟨b, hb, hba⟩ := h a ha
  refine lt_of_lt_of_le hb ?_
  unfold weighted_degree_weighted_degree_ideal
  rw [← tsub_add_cancel_of_le hba, map_add]
  exact Nat.le_add_left _ _

omit [Fact p.Prime] in
lemma coeff_vanishing_in_weighted_ideal {w : ℕ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1}
    (hP : P ∈ mixed_weight_ideal p m κ S w) {I : spanning_communicator_condition fun _ : κ => m + 1} (hI : weighted_degree_weighted_degree_ideal p m I ≤ w) :
    P.coeff I = 0 := by
  by_contra h
  exact absurd (mem_weighted_degree_ideal_iff.mp hP I (mem_support_iff.mpr h)) (not_lt.mpr hI)

lemma zero_constant_coeff_is_weight_one {P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1} (hP : constantCoeff P = 0) :
    weighted_homogeneous_support_condition p m 1 P := by
  intro a ha
  have : a ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp ha) (by rw [← constantCoeff_eq]; exact hP)
  exact weighted_degree_nonzero_positive this

lemma witt_poly_power_degree {P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1} (hP : constantCoeff P = 0) (w : ℕ) :
    P ^ (w + 1) ∈ mixed_weight_ideal p m κ S w := by
  rw [mem_weighted_degree_ideal_iff]
  intro a ha
  have := (zero_constant_coeff_is_weight_one (p := p) (m := m) hP).pow (w + 1) a ha
  unfold weighted_degree_weighted_degree_ideal
  omega

lemma coeff_product_at_max_weight {w : ℕ} {F : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1} (hF : weighted_homogeneous_support_condition p m w F)
    (c : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1) {I : spanning_communicator_condition fun _ : κ => m + 1} (hI : weighted_degree_weighted_degree_ideal p m I = w) :
    (c * F).coeff I = constantCoeff c * F.coeff I := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, I)]
  · simp [constantCoeff_eq]
  · rintro ⟨α, β⟩ hab kernel_nonzero
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hα : α ≠ 0 := by
      rintro rfl
      exact kernel_nonzero (by simp at hab; simp [hab])
    have hβ : F.coeff β = 0 := by
      by_contra h
      have h1 := hF β (mem_support_iff.mpr h)
      have h2 := weighted_degree_nonzero_positive (p := p) (m := m) hα
      have h3 : weighted_degree_weighted_degree_ideal p m I = weighted_degree_weighted_degree_ideal p m α + weighted_degree_weighted_degree_ideal p m β := by
        rw [← hab]; unfold weighted_degree_weighted_degree_ideal; rw [map_add]
      unfold weighted_degree_weighted_degree_ideal at h1 h2 h3 hI
      omega
    rw [hβ, mul_zero]
  · intro h; exact absurd (by simp) h

end Weights

section Cancel
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {κ Ω : Type} [Field Ω]

lemma unit_in_weighted_ideal_quotient {w : ℕ} {b : main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1}
    (hb : constantCoeff b ≠ 0) : IsUnit (Ideal.Quotient.mk (mixed_weight_ideal p m κ Ω w) b) := by
  have hu : IsUnit (Ideal.Quotient.mk (mixed_weight_ideal p m κ Ω w) (C (constantCoeff b))) :=
    (isUnit_iff_ne_zero.mpr hb).map ((Ideal.Quotient.mk _).comp C)
  have hn : IsNilpotent (Ideal.Quotient.mk (mixed_weight_ideal p m κ Ω w) (b - C (constantCoeff b))) :=
    ⟨w + 1, by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact witt_poly_power_degree (by simp) w⟩
  have := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [← map_add, add_sub_cancel] at this

lemma quotient_eq_coeff_mul_const_coeff {w : ℕ} {F G a b : main_hypotheses_bundle_automorphic_transfer_framework_2 Ω fun _ : κ => m + 1} (hF : weighted_homogeneous_support_condition p m w F)
    (h : Ideal.Quotient.mk (mixed_weight_ideal p m κ Ω w) (a * F) =
      Ideal.Quotient.mk (mixed_weight_ideal p m κ Ω w) (b * G))
    (hb : constantCoeff b ≠ 0) {I : spanning_communicator_condition fun _ : κ => m + 1} (hI : weighted_degree_weighted_degree_ideal p m I = w) :
    constantCoeff a * F.coeff I = constantCoeff b * G.coeff I := by
  set mk := Ideal.Quotient.mk (mixed_weight_ideal p m κ Ω w)
  obtain ⟨b', hb'⟩ : ∃ b', mk (b * b') = 1 := by
    obtain ⟨v, boolean_component_weight⟩ := (unit_in_weighted_ideal_quotient (p := p) (w := w) hb).exists_right_inv
    obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective v
    exact ⟨b', by rw [map_mul, boolean_component_weight]⟩
  have hG : mk G = mk ((b' * a) * F) := by
    calc mk G = mk (b * b') * mk G := by rw [hb', one_mul]
    _ = mk b' * mk (b * G) := by simp only [map_mul]; ring
    _ = mk b' * mk (a * F) := by rw [h]
    _ = mk ((b' * a) * F) := by simp only [map_mul]; ring
  have hcoeff : G.coeff I = ((b' * a) * F).coeff I := by
    have h1 := coeff_vanishing_in_weighted_ideal (Ideal.Quotient.eq.mp hG) (le_of_eq hI)
    rwa [coeff_sub, sub_eq_zero] at h1
  have hconst : constantCoeff b * constantCoeff b' = 1 := by
    have h1 : constantCoeff (b * b' - 1) = 0 := by
      rw [constantCoeff_eq]
      exact coeff_vanishing_in_weighted_ideal (Ideal.Quotient.eq.mp (hb'.trans (map_one mk).symm))
        (by simp [weighted_degree_weighted_degree_ideal])
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h1
    exact h1
  rw [hcoeff, coeff_product_at_max_weight hF _ hI, map_mul]
  linear_combination (-(constantCoeff a * F.coeff I)) * hconst

end Cancel

section Witt
variable {p : ℕ} [Fact p.Prime]

lemma equiv_iff_truncate_eq {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    matrix_system_scalar n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    ext j
    simp only [WittVector.coeff_truncate]
    exact h j j.2
  · intro h j hj
    have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, hj⟩ z) h
    simpa only [WittVector.coeff_truncate] using this

omit [Fact p.Prime] in
lemma eval_congr_on_vars {K ι S : Type} [CommRing K] [CommRing S] [Algebra K S] {m : ℕ}
    {x x' : triplet_structure p ι S} (h : ∀ l, matrix_system_scalar (m + 1) (x l) (x' l)) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => m + 1) :
    ev K (fun _ : ι => m + 1) x Q = ev K _ x' Q := by
  unfold ev
  exact congrArg (fun g => aeval g Q) (funext fun v => h v.1.1 v.1.2 v.2)

lemma eval_map_eq_ev {K ι S S' : Type} [CommRing K] [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (x : triplet_structure p ι S) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    f (ev K dep x Q) = ev K dep (triplet_structure.map f.toRingHom x) Q := by
  unfold ev triplet_structure.map
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 1

def witt_lift_plus_teichmuller (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S) (c : μ → S) :
    WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : μ => m + 1) :=
  WittVector.map C a + ∑ k, WittVector.teichmuller p (C (c k)) * teichm_ller_lift p (fun _ : μ => m + 1) S k

def coeff_polynomial (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : μ => m + 1 :=
  ∑ k, C (c k) * X (σ := tree_node_tree_pullback_submodule fun _ : μ => m + 1) ⟨(k, 0), Nat.succ_pos m⟩

lemma coeff_polynomial_const_coeff_zero (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : μ → S) :
    constantCoeff (coeff_polynomial m c) = 0 := by
  unfold coeff_polynomial
  rw [map_sum]
  exact Finset.sum_eq_zero fun k _ => by erw [map_mul, constantCoeff_X, mul_zero]

def partial_inverse_partial_sum (m w : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (t : S) (c : μ → S) :
    main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : μ => m + 1 :=
  C t * ∑ i ∈ Finset.range (w + 1), (-coeff_polynomial m c) ^ i

lemma coeff_polynomial_map (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (c : μ → S) : MvPolynomial.map f (coeff_polynomial m c) = coeff_polynomial m (f ∘ c) := by
  simp only [coeff_polynomial, map_sum, map_mul, map_C, Function.comp_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg _ (map_X f _)

lemma geometric_series_poly_map (m w : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (t : S) (c : μ → S) :
    MvPolynomial.map f (partial_inverse_partial_sum m w t c) = partial_inverse_partial_sum m w (f t) (f ∘ c) := by
  unfold partial_inverse_partial_sum
  simp only [map_mul, map_C, map_sum, map_pow, map_neg, coeff_polynomial_map]

variable (p) in
def witt_vector_from_option_sum (m w : ℕ) {ι μ S : Type} [Fintype μ] [CommRing S] (u : WittVector p S)
    (u' : ι → WittVector p S) (t : ι → S) (y : Option ι → μ → S) :
    triplet_structure p (Option ι ⊕ ι) (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : μ => m + 1) :=
  Sum.elim (fun o => o.elim (witt_lift_plus_teichmuller m u (y none))
      fun l => witt_lift_plus_teichmuller m (u' l) fun a => (u' l).coeff 0 * y (some l) a)
    fun l => WittVector.teichmuller p (partial_inverse_partial_sum m w (t l) (y (some l)))

lemma witt_variable_maps_to_component {μ S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (dep : μ → ℕ)
    (k : μ) :
    WittVector.map (MvPolynomial.map f) (teichm_ller_lift p dep S k) = teichm_ller_lift p dep S' k := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  simp only [teichm_ller_lift, WittVector.coeff_mk]
  split_ifs with h
  · exact map_X f _
  · exact map_zero _

lemma witt_lift_plus_teichmuller_map (m : ℕ) {μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (a : WittVector p S) (c : μ → S) :
    WittVector.map (MvPolynomial.map f) (witt_lift_plus_teichmuller m a c) = witt_lift_plus_teichmuller m (WittVector.map f a) (f ∘ c) := by
  unfold witt_lift_plus_teichmuller
  simp only [map_add, map_sum, map_mul, WittVector.map_teichmuller, map_C, witt_variable_maps_to_component, Function.comp]
  congr 1
  ext j
  simp [WittVector.map_coeff]

lemma witt_vector_from_option_sum_map (m w : ℕ) {ι μ S S' : Type} [Fintype μ] [CommRing S] [CommRing S']
    (f : S →+* S') (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S)
    (y : Option ι → μ → S) :
    triplet_structure.map (MvPolynomial.map f) (witt_vector_from_option_sum p m w u u' t y) =
      witt_vector_from_option_sum p m w (WittVector.map f u) (fun l => WittVector.map f (u' l)) (f ∘ t)
        (fun o a => f (y o a)) := by
  funext z
  rcases z with (_ | l) | l
  · simp [triplet_structure.map, witt_vector_from_option_sum, witt_lift_plus_teichmuller_map]; rfl
  · simp [triplet_structure.map, witt_vector_from_option_sum, witt_lift_plus_teichmuller_map, WittVector.map_coeff, Function.comp_def]
  · change WittVector.map _ (WittVector.teichmuller p _) = WittVector.teichmuller p _
    rw [WittVector.map_teichmuller, geometric_series_poly_map]
    rfl

lemma witt_lift_plus_teichmuller_congr (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] {a a' : WittVector p S}
    (h : matrix_system_scalar (m + 1) a a') (c : μ → S) : matrix_system_scalar (m + 1) (witt_lift_plus_teichmuller m a c) (witt_lift_plus_teichmuller m a' c) := by
  have hC : matrix_system_scalar (m + 1) (WittVector.map (C : S →+* main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : μ => m + 1) a)
      (WittVector.map C a') :=
    fun j hj => by simp [WittVector.map_coeff, h j hj]
  rw [equiv_iff_truncate_eq] at hC ⊢
  unfold witt_lift_plus_teichmuller
  rw [map_add, map_add, hC]

lemma ev_witt_vector_from_option_sum_congr {K : Type} [CommRing K] (m w : ℕ) {ι μ S : Type} [Fintype μ]
    [CommRing S] [Algebra K S] {u v : WittVector p S} {u' v' : ι → WittVector p S}
    (hu : matrix_system_scalar (m + 1) u v)
    (hu' : ∀ l, matrix_system_scalar (m + 1) (u' l) (v' l)) (h0 : ∀ l, (u' l).coeff 0 = (v' l).coeff 0) (t : ι → S)
    (y : Option ι → μ → S) (R : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : Option ι ⊕ ι => m + 1) :
    ev K _ (witt_vector_from_option_sum p m w u u' t y) R = ev K _ (witt_vector_from_option_sum p m w v v' t y) R := by
  apply eval_congr_on_vars
  rintro ((_ | l) | l)
  · exact witt_lift_plus_teichmuller_congr m hu _
  · simp only [witt_vector_from_option_sum, Sum.elim_inl, Option.elim, h0]
    exact witt_lift_plus_teichmuller_congr m (hu' l) _
  · exact fun _ _ => rfl

lemma witt_vector_ghost_coeff_zero (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (a : WittVector p S)
    (c : μ → S) : (witt_lift_plus_teichmuller m a c).coeff 0 = C (a.coeff 0) + coeff_polynomial m c := by
  have h := congrArg (fun z => WittVector.constantCoeff z) (rfl : witt_lift_plus_teichmuller m a c = witt_lift_plus_teichmuller m a c)
  simp only [witt_lift_plus_teichmuller, ← WittVector.constantCoeff_apply, map_add, map_sum, map_mul] at h ⊢
  simp [WittVector.constantCoeff_apply, WittVector.map_coeff, teichm_ller_lift, coeff_polynomial]

end Witt

end weighted_degree_ideal

end bounded_height_framework.V.four_distinct_indices
