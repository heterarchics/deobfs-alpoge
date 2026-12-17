module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open MvPolynomial

theorem weight_two_var_eq (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, bounded_height_framework.diophantine_approximation_bounds_2.wt]

def weighted_degree_finsupp_set (a b u : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (((Finset.range (u + 1)) ×ˢ (Finset.range (u + 1))).image
    fun q => Finsupp.single 0 q.1 + Finsupp.single 1 q.2).filter
      fun d => Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) d = u

theorem mem_weighted_degree_finsupp_iff {a b u : ℕ} (ha : 0 < a) (hb : 0 < b) (d : Fin 2 →₀ ℕ) :
    d ∈ weighted_degree_finsupp_set a b u ↔ Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) d = u := by
  unfold weighted_degree_finsupp_set
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h => h.2, fun h => ⟨⟨(d 0, d 1), ?_, ?_⟩, h⟩⟩
  · rw [weight_two_var_eq] at h
    have h0 := Nat.le_mul_of_pos_right (d 0) ha
    have h1 := Nat.le_mul_of_pos_right (d 1) hb
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · refine Finsupp.ext fun i => ?_
    fin_cases i <;> simp

theorem weighted_homog_submodule_eq_restrict (K : Type) [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    weightedHomogeneousSubmodule K (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) u =
      restrictSupport K (↑(weighted_degree_finsupp_set a b u) : Set (Fin 2 →₀ ℕ)) := by
  ext f
  rw [mem_weightedHomogeneousSubmodule, mem_restrictSupport_iff]
  constructor
  · intro hf d hd
    rw [Finset.mem_coe, mem_weighted_degree_finsupp_iff ha hb]
    exact hf (mem_support_iff.1 hd)
  · intro hs d hd
    exact (mem_weighted_degree_finsupp_iff ha hb d).1 (hs (mem_support_iff.2 hd))

theorem weighted_homog_submodule_finite_dim (K : Type) [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    FiniteDimensional K (weightedHomogeneousSubmodule K (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) u) := by
  rw [weighted_homog_submodule_eq_restrict K ha hb u]
  exact Module.Finite.of_basis (basisRestrictSupport K _)

theorem weighted_homog_submodule_finrank (K : Type) [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    Module.finrank K (weightedHomogeneousSubmodule K (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) u) = (weighted_degree_finsupp_set a b u).card := by
  rw [weighted_homog_submodule_eq_restrict K ha hb u, Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)]
  simp

theorem weighted_degree_filter_card_le {a b w n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    ((weighted_degree_finsupp_set a b w).filter fun d => d 0 < n * b).card ≤ n := by
  have key := Finset.card_le_card_of_injOn (s := (weighted_degree_finsupp_set a b w).filter fun d => d 0 < n * b)
    (t := Finset.range n) (fun d : Fin 2 →₀ ℕ => d 0 / b)
    (by
      intro d hd
      have hd' := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2
      simp only [Finset.mem_coe, Finset.mem_range]
      exact (Nat.div_lt_iff_lt_mul hb).2 hd')
    (by
      intro d hd d' hd' heq
      have e := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).1
      have e' := (Finset.mem_filter.1 (Finset.mem_coe.1 hd')).1
      rw [mem_weighted_degree_finsupp_iff ha hb, weight_two_var_eq] at e e'
      simp only at heq
      have hm : d 0 * a % b = d' 0 * a % b := by
        have := congrArg (· % b) (e.trans e'.symm)
        simpa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_right] using this
      have infimum_related_value : d 0 % b = d' 0 % b := Nat.ModEq.cancel_right_of_coprime (Nat.coprime_comm.mp hab) hm
      have h0 : d 0 = d' 0 := by
        rw [← Nat.div_add_mod (d 0) b, ← Nat.div_add_mod (d' 0) b, heq, infimum_related_value]
      have h1 : d 1 = d' 1 := by
        rw [h0] at e
        exact Nat.eq_of_mul_eq_mul_right hb (by omega)
      exact Finsupp.ext (Fin.forall_fin_two.2 ⟨h0, h1⟩))
  simpa using key

theorem weighted_degree_card_sub_ineq {a b w n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hw : n * b * a ≤ w) :
    (weighted_degree_finsupp_set a b w).card ≤ (weighted_degree_finsupp_set a b (w - n * b * a)).card + n := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := weighted_degree_finsupp_set a b w) fun d => d 0 < n * b
  have hlt := weighted_degree_filter_card_le (w := w) (n := n) ha hb hab
  have independent_on_Z : ((weighted_degree_finsupp_set a b w).filter fun d => ¬ d 0 < n * b).card ≤ (weighted_degree_finsupp_set a b (w - n * b * a)).card := by
    refine Finset.card_le_card_of_injOn (fun d : Fin 2 →₀ ℕ => d - Finsupp.single 0 (n * b)) ?_ ?_
    · intro d hd
      obtain ⟨e, hd'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hd)
      rw [mem_weighted_degree_finsupp_iff ha hb, weight_two_var_eq] at e
      rw [Finset.mem_coe, mem_weighted_degree_finsupp_iff ha hb, weight_two_var_eq]
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      rw [Finsupp.single_eq_of_ne (by decide), Nat.sub_zero, Nat.sub_mul]
      have : n * b * a ≤ d 0 * a := Nat.mul_le_mul_right a (by omega)
      omega
    · intro d hd d' hd' heq
      have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hd')).2
      have l1 : Finsupp.single 0 (n * b) ≤ d := Finsupp.single_le_iff.2 (by omega)
      have q_times_H1_times_exp_le_H1_pi : Finsupp.single 0 (n * b) ≤ d' := Finsupp.single_le_iff.2 (by omega)
      simp only at heq
      rw [← tsub_add_cancel_of_le l1, ← tsub_add_cancel_of_le q_times_H1_times_exp_le_H1_pi, heq]
  omega

theorem weighted_degree_card_le_when_small {a b w n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hw : w < n * b * a) : (weighted_degree_finsupp_set a b w).card ≤ n := by
  have cubic_diophantine_bound_for_helper_fn : ((weighted_degree_finsupp_set a b w).filter fun d => d 0 < n * b) = weighted_degree_finsupp_set a b w := by
    refine Finset.filter_true_of_mem fun d hd => ?_
    rw [mem_weighted_degree_finsupp_iff ha hb, weight_two_var_eq] at hd
    exact Nat.lt_of_mul_lt_mul_right (a := a) (by omega)
  rw [← cubic_diophantine_bound_for_helper_fn]
  exact weighted_degree_filter_card_le ha hb hab

theorem weighted_degree_proposition_holds : linear_map_vanishing_implies_divisibility := by
  intro p _ a b δ m w h ha hb hab log_height_division_bound height_bound_with_discriminant_height_and_lattice_definitions hh
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = m * (δ / (a * b)) := ⟨_, rfl⟩
  rw [← hn]
  have hk : δ = a * b * (δ / (a * b)) := (Nat.mul_div_cancel' log_height_division_bound).symm
  have hδ : m * δ = n * b * a := by
    rw [hn]
    conv_lhs => rw [hk]
    ring
  let V := weightedHomogeneousSubmodule (base_ring_p p) (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) w
  let I : Submodule (base_ring_p p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) := (Ideal.span {h ^ m}).restrictScalars (base_ring_p p)
  let height_pi_product : Submodule (base_ring_p p) V := I.comap V.subtype
  haveI : FiniteDimensional (base_ring_p p) V := weighted_homog_submodule_finite_dim (base_ring_p p) ha hb w
  have hV : Module.finrank (base_ring_p p) V = (weighted_degree_finsupp_set a b w).card := weighted_homog_submodule_finrank (base_ring_p p) ha hb w
  have hsum := Submodule.finrank_quotient_add_finrank height_pi_product
  have hq : Module.finrank (base_ring_p p) (V ⧸ height_pi_product) ≤ n := by
    by_cases hw : n * b * a ≤ w
    · let V' := weightedHomogeneousSubmodule (base_ring_p p) (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (w - n * b * a)
      haveI : FiniteDimensional (base_ring_p p) V' := weighted_homog_submodule_finite_dim (base_ring_p p) ha hb (w - n * b * a)
      have h_span_membership_2 : ∀ g : V', h ^ m * (g : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) ∈ V := fun g => by
        rw [mem_weightedHomogeneousSubmodule]
        have := (hh.pow m).mul ((mem_weightedHomogeneousSubmodule _ _ _ _).1 g.2)
        convert this using 1
        rw [smul_eq_mul, hδ]
        omega
      let φ : V' →ₗ[base_ring_p p] height_pi_product :=
        LinearMap.codRestrict height_pi_product
          (LinearMap.codRestrict V ((LinearMap.mulLeft (base_ring_p p) (h ^ m)).comp V'.subtype) h_span_membership_2)
          (fun g => by
            simp only [height_pi_product, I, Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.coe_subtype,
              LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, Ideal.mem_span_singleton]
            exact dvd_mul_right _ _)
      have hφ : Function.Injective φ := by
        intro g g' hgg
        have e : h ^ m * (g : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) = h ^ m * (g' : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) := congrArg (fun x : height_pi_product => ((x : V) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p)) hgg
        exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero m height_bound_with_discriminant_height_and_lattice_definitions) e)
      have h1 := LinearMap.finrank_le_finrank_of_injective hφ
      have h2 : Module.finrank (base_ring_p p) V' = (weighted_degree_finsupp_set a b (w - n * b * a)).card := weighted_homog_submodule_finrank (base_ring_p p) ha hb (w - n * b * a)
      have h3 := weighted_degree_card_sub_ineq ha hb hab hw
      omega
    · have h3 := weighted_degree_card_le_when_small (w := w) (n := n) ha hb hab (by omega)
      omega
  obtain ⟨j, hj⟩ : ∃ j : (V ⧸ height_pi_product) →ₗ[base_ring_p p] (Fin n → base_ring_p p), Function.Injective j := by
    let e := (Module.finBasis (base_ring_p p) (V ⧸ height_pi_product)).equivFun
    let ext : (Fin (Module.finrank (base_ring_p p) (V ⧸ height_pi_product)) → base_ring_p p) →ₗ[base_ring_p p] (Fin n → base_ring_p p) :=
      LinearMap.pi fun i => if hi : (i : ℕ) < Module.finrank (base_ring_p p) (V ⧸ height_pi_product) then LinearMap.proj ⟨i, hi⟩ else 0
    refine ⟨ext ∘ₗ e.toLinearMap, fun x y hxy => e.injective (funext fun i => ?_)⟩
    have := congrFun hxy ⟨i, lt_of_lt_of_le i.2 hq⟩
    simpa [ext] using this
  let P : mv_poly_ring_weighted_homogeneity_frobenius_approximation p →ₗ[base_ring_p p] V := LinearMap.codRestrict V (weightedHomogeneousComponent (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) w)
    (fun f => (mem_weightedHomogeneousSubmodule _ _ _ _).2 (weightedHomogeneousComponent_isWeightedHomogeneous _ _))
  refine ⟨j ∘ₗ height_pi_product.mkQ ∘ₗ P, fun f hf hL => ?_⟩
  have h0 : j (height_pi_product.mkQ (P f)) = j 0 := by
    rw [map_zero]
    exact hL
  have h1 : height_pi_product.mkQ (P f) = 0 := hj h0
  have h2 : P f ∈ height_pi_product := by
    rw [← Submodule.ker_mkQ height_pi_product, LinearMap.mem_ker]
    exact h1
  have h3 : ((P f : V) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) = f := hf.weightedHomogeneousComponent_same
  have h4 : ((P f : V) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) ∈ I := h2
  rw [h3] at h4
  simpa [I, Submodule.restrictScalars_mem, Ideal.mem_span_singleton] using h4

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
