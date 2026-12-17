import Mathlib
import Proofs.bivariate_poly_degree
import Proofs.bivariate_swap_degree

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_comparison_framework

open Polynomial

variable {L : Type} [Field L]

namespace C

noncomputable def twisted_linear_map_from_pair {W : Type*} [AddCommGroup W] [Module L W] (product_finite_type : L[X][X])
    (substitution_hom : W →ₗ[L] L[X][X]) (r s : ℕ) : (W × box_submodule_box_space_evaluation (L := L) r s) →ₗ[L] L[X][X] :=
  substitution_hom.comp (LinearMap.fst L W (box_submodule_box_space_evaluation r s)) - (LinearMap.mulLeft L product_finite_type).comp
    ((box_submodule_box_space_evaluation r s).subtype.comp (LinearMap.snd L W (box_submodule_box_space_evaluation r s)))

theorem twisted_linear_map_eval {W : Type*} [AddCommGroup W] [Module L W] (product_finite_type : L[X][X])
    (substitution_hom : W →ₗ[L] L[X][X]) (r s : ℕ) (x : W × box_submodule_box_space_evaluation (L := L) r s) :
    twisted_linear_map_from_pair product_finite_type substitution_hom r s x = substitution_hom x.1 - product_finite_type * (x.2 : L[X][X]) := rfl

noncomputable def constant_to_poly_linear_map : L[X] →ₗ[L] L[X][X] where
  toFun u := C u
  map_add' u v := map_add C u v
  map_smul' c u := by simp [Polynomial.smul_C]

noncomputable def twisted_map_right_mul_minus_const (G : L[X][X]) (r s n : ℕ) :
    (box_submodule_box_space_evaluation (L := L) r s × degreeLT L n) →ₗ[L] L[X][X] :=
  (LinearMap.mulRight L G).comp ((box_submodule_box_space_evaluation r s).subtype.comp (LinearMap.fst L _ _)) -
    constant_to_poly_linear_map.comp ((degreeLT L n).subtype.comp (LinearMap.snd L _ _))

theorem twisted_map_right_eval (G : L[X][X]) (r s n : ℕ) (c : box_submodule_box_space_evaluation (L := L) r s × degreeLT L n) :
    twisted_map_right_mul_minus_const G r s n c = (c.1 : L[X][X]) * G - C (c.2 : L[X]) := rfl

noncomputable def left_mul_linear_map_box_space_evaluation (product_finite_type : L[X][X]) (r s : ℕ) : box_submodule_box_space_evaluation (L := L) r s →ₗ[L] L[X][X] :=
  (LinearMap.mulLeft L product_finite_type).comp (box_submodule_box_space_evaluation r s).subtype

theorem left_mul_linear_map_eval (product_finite_type : L[X][X]) (r s : ℕ) (R : box_submodule_box_space_evaluation (L := L) r s) :
    left_mul_linear_map_box_space_evaluation product_finite_type r s R = product_finite_type * (R : L[X][X]) := rfl

end C

theorem spectrum_map_composition {product_finite_type : L[X][X]} (h_transcendental_cond : product_finite_type ≠ 0) {p q : ℕ} (hp : bivariate_swap_nat_degree product_finite_type ≤ p) (hq : bivariate_nat_degree product_finite_type ≤ q)
    {W : Type*} [AddCommGroup W] [Module L W] (substitution_hom : W →ₗ[L] L[X][X])
    (hps : ∀ c, substitution_hom c ∈ box p q)
    (hW : (p + 1) * (q + 1) - (p + 1 - bivariate_swap_nat_degree product_finite_type) * (q + 1 - bivariate_nat_degree product_finite_type) < Module.finrank L W) :
    ∃ c, c ≠ 0 ∧ product_finite_type ∣ substitution_hom c := by
  classical
  set a := bivariate_swap_nat_degree product_finite_type
  set b := bivariate_nat_degree product_finite_type
  have hmem : ∀ x : W × height_comparison_framework.C.box_submodule_box_space_evaluation (L := L) (p - a) (q - b),
      substitution_hom x.1 - product_finite_type * (x.2 : L[X][X]) ∈ height_comparison_framework.C.box_submodule_box_space_evaluation (L := L) p q := by
    intro x
    have h1 := height_comparison_framework.C.box_mul_mem (p := a) (q := b) ⟨le_rfl, le_rfl⟩
      (height_comparison_framework.C.box_submodule_mem_iff.mp x.2.2)
    have h2 := height_comparison_framework.C.box_superset (L := L) (by omega : a + (p - a) ≤ p) (by omega : b + (q - b) ≤ q) h1
    exact (height_comparison_framework.C.box_submodule_box_space_evaluation p q).sub_mem (hps x.1) h2
  obtain ⟨T, hT⟩ : ∃ T : (W × height_comparison_framework.C.box_submodule_box_space_evaluation (L := L) (p - a) (q - b)) →ₗ[L]
      height_comparison_framework.C.box_submodule_box_space_evaluation (L := L) p q, ∀ x, (T x : L[X][X]) = substitution_hom x.1 - product_finite_type * (x.2 : L[X][X]) :=
    ⟨LinearMap.codRestrict _ (height_comparison_framework.C.twisted_linear_map_from_pair product_finite_type substitution_hom (p - a) (q - b)) hmem, fun x => rfl⟩
  have hpos : 0 < Module.finrank L W := lt_of_le_of_lt (Nat.zero_le _) hW
  have : FiniteDimensional L W := Module.finite_of_finrank_pos hpos
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hle : Module.finrank L (LinearMap.range T) ≤ (p + 1) * (q + 1) := by
    rw [← height_comparison_framework.valuation_etale_compatibility (L := L) p q]
    exact Submodule.finrank_le _
  rw [Module.finrank_prod, height_comparison_framework.valuation_etale_compatibility] at hrn
  have existence_of_differentiable_determinant_function : 0 < Module.finrank L (LinearMap.ker T) := by
    have e : p - a + 1 = p + 1 - a := by omega
    have e' : q - b + 1 = q + 1 - b := by omega
    rw [e, e'] at hrn
    generalize Module.finrank L (LinearMap.ker T) = K at hrn ⊢
    generalize Module.finrank L (LinearMap.range T) = good_ring at hrn hle
    generalize Module.finrank L W = F at hrn hW
    generalize (p + 1) * (q + 1) = X at hle hW
    generalize (p + 1 - a) * (q + 1 - b) = Y at hrn hW
    omega
  have kernel_nonzero : LinearMap.ker T ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at existence_of_differentiable_determinant_function
    exact lt_irrefl 0 existence_of_differentiable_determinant_function
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kernel_nonzero
  rw [LinearMap.mem_ker] at hx
  have hx' : substitution_hom x.1 - product_finite_type * (x.2 : L[X][X]) = 0 := by
    have := congrArg Subtype.val hx
    rw [hT] at this
    simpa using this
  refine ⟨x.1, ?_, ⟨x.2, sub_eq_zero.mp hx'⟩⟩
  intro h1
  apply hx0
  have h2 : product_finite_type * (x.2 : L[X][X]) = 0 := by
    rw [h1, map_zero, zero_sub, neg_eq_zero] at hx'
    exact hx'
  have h3 : (x.2 : L[X][X]) = 0 := (mul_eq_zero.mp h2).resolve_left h_transcendental_cond
  exact Prod.ext h1 (Subtype.ext h3)

namespace C

theorem card_bound_from_degree {m : ℕ} {product_finite_type : L[X][X]} (h_transcendental_cond : transcendental_extension_class_derivation_conductor_valuation m product_finite_type) (Z : Finset (L × L))
    (morphism_evaluation_at_points : ∀ z ∈ Z, z ∈ bivariate_zero_set product_finite_type) (S : Finset L) (hS : ∀ z ∈ Z, z.1 ∈ S) :
    Z.card ≤ S.card * bivariate_nat_degree product_finite_type := by
  classical
  calc Z.card ≤ bivariate_nat_degree product_finite_type * (Z.image Prod.fst).card := by
        apply Finset.card_le_mul_card_image
        intro x _
        have : ((Z.filter fun z => z.1 = x).image Prod.snd).card =
            (Z.filter fun z => z.1 = x).card := by
          apply Finset.card_image_of_injOn
          intro derivation_pair_in_closure coordinate_satisfies_H total_scale hz2 h
          rw [Finset.mem_coe, Finset.mem_filter] at coordinate_satisfies_H hz2
          exact Prod.ext (coordinate_satisfies_H.2.trans hz2.2.symm) h
        rw [← this]
        apply height_comparison_framework.C.fiber_card_bound_x h_transcendental_cond x
        intro y hy
        simp only [Finset.mem_image, Finset.mem_filter] at hy
        obtain ⟨z, ⟨hz, hzx⟩, rfl⟩ := hy
        subst hzx
        exact morphism_evaluation_at_points z hz
    _ ≤ bivariate_nat_degree product_finite_type * S.card := by
        apply Nat.mul_le_mul_left
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_image] at hx
        obtain ⟨z, hz, rfl⟩ := hx
        exact hS z hz
    _ = S.card * bivariate_nat_degree product_finite_type := Nat.mul_comm _ _

end C

theorem galois_ring_of_integers {m : ℕ} {product_finite_type : L[X][X]} (h_transcendental_cond : transcendental_extension_class_derivation_conductor_valuation m product_finite_type) {p q : ℕ} {G : L[X][X]}
    (hG : G ∈ box p q) (hdvd : ¬ product_finite_type ∣ G) (Z : Finset (L × L))
    (morphism_evaluation_at_points : ∀ z ∈ Z, z ∈ bivariate_zero_set product_finite_type ∧ z ∈ bivariate_zero_set G) : Z.card ≤ m ^ 2 * (p + q) := by
  classical
  have imaginary_part_inequality := h_transcendental_cond.2.1
  have ham := h_transcendental_cond.2.2.1
  have hb1 := h_transcendental_cond.2.2.2.1
  have main_result_assembled_ultrametric_germ_davenport := h_transcendental_cond.2.2.2.2
  have hm : 1 ≤ m := imaginary_part_inequality.trans ham
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    set g := G.coeff 0 with g_def
    have h_min_spec : G = C g := eq_C_of_natDegree_le_zero hG.2
    have hg : g ≠ 0 := by
      intro h
      apply hdvd
      rw [h_min_spec, h, C_0]
      exact dvd_zero _
    have h_nat_degree_le_p : g.natDegree ≤ p := by
      have := hG.1
      rw [h_min_spec] at this
      unfold bivariate_swap_nat_degree at this
      rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective] at this
      exact this
    have h1 := height_comparison_framework.C.card_bound_from_degree h_transcendental_cond Z (fun z hz => (morphism_evaluation_at_points z hz).1) g.roots.toFinset (by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
      have := (morphism_evaluation_at_points z hz).2
      change G.evalEval z.1 z.2 = 0 at this
      rw [h_min_spec, evalEval_C] at this
      exact this)
    have h2 : g.roots.toFinset.card ≤ p :=
      ((Multiset.toFinset_card_le _).trans (card_roots' g)).trans h_nat_degree_le_p
    calc Z.card ≤ _ := h1
      _ ≤ p * m := Nat.mul_le_mul h2 main_result_assembled_ultrametric_germ_davenport
      _ ≤ m ^ 2 * (p + 0) := by
          rw [add_zero]
          nlinarith [Nat.mul_le_mul_left (p * m) hm]
  · set a := bivariate_swap_nat_degree product_finite_type with a_norm_sq
    set b := bivariate_nat_degree product_finite_type with b_def_2
    set n := p * b + a * q with hn
    have hpn : p ≤ n := le_trans (Nat.le_mul_of_pos_right p hb1) (Nat.le_add_right _ _)
    have han : a ≤ n := le_trans (Nat.le_mul_of_pos_right a hq) (Nat.le_add_left _ _)
    obtain ⟨substitution_hom, substitution_hom_exists⟩ : ∃ substitution_hom : (height_comparison_framework.C.box_submodule_box_space_evaluation (L := L) (n - p) (b - 1) × degreeLT L (n + 1))
        →ₗ[L] L[X][X], ∀ c, substitution_hom c = (c.1 : L[X][X]) * G - C (c.2 : L[X]) :=
      ⟨height_comparison_framework.C.twisted_map_right_mul_minus_const G (n - p) (b - 1) (n + 1), fun c => rfl⟩
    have hps : ∀ c, substitution_hom c ∈ box n (q + b - 1) := by
      intro c
      rw [substitution_hom_exists]
      have h1 : (c.1 : L[X][X]) * G ∈ box n (q + b - 1) := by
        have := height_comparison_framework.C.box_mul_mem (height_comparison_framework.C.box_submodule_mem_iff.mp c.1.2) hG
        exact height_comparison_framework.C.box_superset (by omega) (by omega) this
      have h2 : (C (c.2 : L[X]) : L[X][X]) ∈ box n (q + b - 1) := by
        have := height_comparison_framework.C.C_in_box (height_comparison_framework.C.degreeLT_natDegree_le_box_space_evaluation c.2.2)
        exact height_comparison_framework.C.box_superset le_rfl (Nat.zero_le _) this
      exact (height_comparison_framework.C.box_submodule_box_space_evaluation n (q + b - 1)).sub_mem h1 h2
    have h_orthogonal_3 : Module.finrank L (height_comparison_framework.C.box_submodule_box_space_evaluation (L := L) (n - p) (b - 1) × degreeLT L (n + 1)) =
        (n - p + 1) * (b - 1 + 1) + (n + 1) := by
      rw [Module.finrank_prod, height_comparison_framework.valuation_etale_compatibility, (Polynomial.degreeLTEquiv L (n + 1)).finrank_eq,
        Module.finrank_fin_fun]
    have hW : (n + 1) * (q + b - 1 + 1) - (n + 1 - a) * (q + b - 1 + 1 - b) <
        Module.finrank L (height_comparison_framework.C.box_submodule_box_space_evaluation (L := L) (n - p) (b - 1) × degreeLT L (n + 1)) := by
      rw [h_orthogonal_3]
      have e1 : q + b - 1 + 1 = q + b := by omega
      have e2 : q + b - b = q := by omega
      have eval_rename_sum_inr_eq_aeval_map : b - 1 + 1 = b := by omega
      rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]
      have hle : (n + 1 - a) * q ≤ (n + 1) * (q + b) :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_add_right _ _)
      have ha' : a ≤ n + 1 := by omega
      have hnz : (n : ℤ) = p * b + a * q := by rw [hn]; push_cast; ring
      zify [hle, ha', hpn]
      nlinarith [hnz]
    obtain ⟨c, hc0, hc⟩ := height_comparison_framework.spectrum_map_composition (height_comparison_framework.C.transcendental_extension_class_derivation_conductor_valuation.ne_zero_of_equiv h_transcendental_cond) (p := n) (q := q + b - 1) han (by omega) substitution_hom hps hW
    rw [substitution_hom_exists] at hc
    have hR : (c.2 : L[X]) ≠ 0 := by
      intro r_nonneg
      apply hc0
      have hP : (c.1 : L[X][X]) = 0 := by
        rw [r_nonneg, C_0, sub_zero] at hc
        have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp h_transcendental_cond.1
        rcases hprime.dvd_or_dvd hc with h | h
        · obtain ⟨S, hS⟩ := h
          by_contra kernel_nonzero
          have hS0 : S ≠ 0 := by
            rintro rfl
            rw [mul_zero] at hS
            exact kernel_nonzero hS
          have := (height_comparison_framework.C.box_submodule_mem_iff.mp c.1.2).2
          rw [hS, height_comparison_framework.C.nat_deg_y_mul_eq (height_comparison_framework.C.transcendental_extension_class_derivation_conductor_valuation.ne_zero_of_equiv h_transcendental_cond) hS0] at this
          omega
        · exact absurd h hdvd
      exact Prod.ext (Subtype.ext (by simpa using hP)) (Subtype.ext (by simpa using r_nonneg))
    have hroots : ∀ z ∈ Z, z.1 ∈ (c.2 : L[X]).roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots hR, IsRoot.def]
      have h1 := evalEval_dvd z.1 z.2 hc
      have h_eval_zero_15 : product_finite_type.evalEval z.1 z.2 = 0 := (morphism_evaluation_at_points z hz).1
      have h_last_component_6 : G.evalEval z.1 z.2 = 0 := (morphism_evaluation_at_points z hz).2
      rw [h_eval_zero_15, zero_dvd_iff, evalEval_sub, evalEval_mul, evalEval_C, h_last_component_6, mul_zero, zero_sub,
        neg_eq_zero] at h1
      exact h1
    have hcard := height_comparison_framework.C.card_bound_from_degree h_transcendental_cond Z (fun z hz => (morphism_evaluation_at_points z hz).1) _ hroots
    have hrc : (c.2 : L[X]).roots.toFinset.card ≤ n :=
      ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans
        (height_comparison_framework.C.degreeLT_natDegree_le_box_space_evaluation c.2.2)
    calc Z.card ≤ _ := hcard
      _ ≤ n * b := Nat.mul_le_mul_right _ hrc
      _ = p * (b * b) + q * (a * b) := by rw [hn]; ring
      _ ≤ p * (m * m) + q * (m * m) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul main_result_assembled_ultrametric_germ_davenport main_result_assembled_ultrametric_germ_davenport))
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul ham main_result_assembled_ultrametric_germ_davenport))
      _ = m ^ 2 * (p + q) := by ring

namespace C

noncomputable def derivation_eval_on_basis (Z : Set (L × L)) : L[X][X] →ₗ[L] (Z → L) where
  toFun G := fun z => G.evalEval z.1.1 z.1.2
  map_add' := by
    intro G H
    funext z
    exact evalEval_add _ _ G H
  map_smul' := by
    intro c G
    funext z
    simp [evalEval_smul]

theorem evaluation_map_apply (Z : Set (L × L)) (G : L[X][X]) (z : Z) :
    derivation_eval_on_basis Z G z = G.evalEval z.1.1 z.1.2 := rfl

noncomputable def box_submodule_image (Z : Set (L × L)) (p q : ℕ) : Submodule L (Z → L) :=
  (box_submodule_box_space_evaluation p q).map (derivation_eval_on_basis Z)

end C

theorem ring_hom_commutes {m k : ℕ} {product_finite_type : L[X][X]} (h_transcendental_cond : transcendental_extension_class_derivation_conductor_valuation m product_finite_type) {Z : Set (L × L)}
    (morphism_evaluation_at_points : Z ⊆ bivariate_zero_set product_finite_type) (quotient_eval_jacobian_determinant : Finset (L × L)) (jac_det_field : (quotient_eval_jacobian_determinant : Set (L × L)) ⊆ Z)
    (hcard : 2 * m ^ 2 * k < quotient_eval_jacobian_determinant.card) (hk : m ≤ k) :
    (∀ f ∈ C.box_submodule_image Z k k, (∀ z : Z, (z : L × L) ∈ quotient_eval_jacobian_determinant → f z = 0) → f = 0) ∧
      Module.finrank L (C.box_submodule_image Z k k) = (bivariate_swap_nat_degree product_finite_type + bivariate_nat_degree product_finite_type) * (k + 1) - bivariate_swap_nat_degree product_finite_type * bivariate_nat_degree product_finite_type := by
  classical
  have h_box_divides : ∀ G : L[X][X], G ∈ box k k → (∀ z ∈ quotient_eval_jacobian_determinant, z ∈ bivariate_zero_set G) → product_finite_type ∣ G := by
    intro G hG h0
    by_contra hnd
    have h1 := height_comparison_framework.galois_ring_of_integers h_transcendental_cond hG hnd quotient_eval_jacobian_determinant (fun z hz => ⟨morphism_evaluation_at_points (jac_det_field hz), h0 z hz⟩)
    have h2 : quotient_eval_jacobian_determinant.card ≤ 2 * m ^ 2 * k := by
      calc quotient_eval_jacobian_determinant.card ≤ m ^ 2 * (k + k) := h1
        _ = 2 * m ^ 2 * k := by ring
    exact absurd hcard (not_lt.mpr h2)
  have h_homogeneous_in_set : ∀ G : L[X][X], product_finite_type ∣ G → ∀ z ∈ Z, z ∈ bivariate_zero_set G := by
    intro G hG z hz
    obtain ⟨R, rfl⟩ := hG
    show Polynomial.evalEval z.1 z.2 (product_finite_type * R) = 0
    have h := morphism_evaluation_at_points hz
    change product_finite_type.evalEval z.1 z.2 = 0 at h
    rw [evalEval_mul, h, zero_mul]
  refine ⟨?_, ?_⟩
  · intro f hf h0
    obtain ⟨G, hG, rfl⟩ := Submodule.mem_map.mp hf
    have hd := h_box_divides G hG (fun z hz => h0 ⟨z, jac_det_field hz⟩ hz)
    funext z
    exact h_homogeneous_in_set G hd z z.2
  · set a := bivariate_swap_nat_degree product_finite_type
    set b := bivariate_nat_degree product_finite_type
    have hak : a ≤ k := h_transcendental_cond.2.2.1.trans hk
    have h_dim_bound : b ≤ k := h_transcendental_cond.2.2.2.2.trans hk
    obtain ⟨T, hT, hrange⟩ : ∃ T : height_comparison_framework.C.box_submodule_box_space_evaluation (L := L) k k →ₗ[L] (Z → L),
        (∀ G, T G = height_comparison_framework.C.derivation_eval_on_basis Z (G : L[X][X])) ∧ LinearMap.range T = height_comparison_framework.C.box_submodule_image Z k k :=
      ⟨(height_comparison_framework.C.derivation_eval_on_basis Z).comp (height_comparison_framework.C.box_submodule_box_space_evaluation k k).subtype, fun G => rfl, by
        rw [LinearMap.range_comp, Submodule.range_subtype]
        rfl⟩
    have hmem : ∀ R : height_comparison_framework.C.box_submodule_box_space_evaluation (L := L) (k - a) (k - b),
        product_finite_type * (R : L[X][X]) ∈ height_comparison_framework.C.box_submodule_box_space_evaluation (L := L) k k := by
      intro R
      have := height_comparison_framework.C.box_mul_mem (p := a) (q := b) ⟨le_rfl, le_rfl⟩ (height_comparison_framework.C.box_submodule_mem_iff.mp R.2)
      exact height_comparison_framework.C.box_superset (by omega) (by omega) this
    obtain ⟨M, hM⟩ : ∃ M : height_comparison_framework.C.box_submodule_box_space_evaluation (L := L) (k - a) (k - b) →ₗ[L]
        height_comparison_framework.C.box_submodule_box_space_evaluation (L := L) k k, ∀ R, (M R : L[X][X]) = product_finite_type * (R : L[X][X]) :=
      ⟨LinearMap.codRestrict _ (height_comparison_framework.C.left_mul_linear_map_box_space_evaluation product_finite_type (k - a) (k - b)) hmem, fun R => rfl⟩
    have m_injective : Function.Injective M := by
      intro R S h
      have h' : product_finite_type * (R : L[X][X]) = product_finite_type * S := by
        rw [← hM, ← hM]
        exact congrArg Subtype.val h
      exact Subtype.ext (mul_left_cancel₀ (height_comparison_framework.C.transcendental_extension_class_derivation_conductor_valuation.ne_zero_of_equiv h_transcendental_cond) h')
    have existence_of_differentiable_determinant_function : LinearMap.range M = LinearMap.ker T := by
      ext G
      constructor
      · rintro ⟨R, rfl⟩
        rw [LinearMap.mem_ker]
        funext z
        rw [hT]
        exact h_homogeneous_in_set _ ⟨R, hM R⟩ z z.2
      · intro hG
        rw [LinearMap.mem_ker] at hG
        have hd := h_box_divides G (height_comparison_framework.C.box_submodule_mem_iff.mp G.2) (fun z hz => by
          have := congrFun hG ⟨z, jac_det_field hz⟩
          rw [hT] at this
          exact this)
        obtain ⟨R, hR, all_evals_vanish_4⟩ := height_comparison_framework.C.divisibility_in_box_reduces_degree (height_comparison_framework.C.transcendental_extension_class_derivation_conductor_valuation.ne_zero_of_equiv h_transcendental_cond)
          (height_comparison_framework.C.box_submodule_mem_iff.mp G.2) hd
        exact ⟨⟨R, hR⟩, Subtype.ext (by rw [hM]; exact all_evals_vanish_4.symm)⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [hrange, ← existence_of_differentiable_determinant_function, LinearMap.finrank_range_of_inj m_injective, height_comparison_framework.valuation_etale_compatibility, height_comparison_framework.valuation_etale_compatibility] at hrn
    have hab : a * b ≤ (a + b) * (k + 1) := Nat.mul_le_mul (Nat.le_add_right a b) (by omega)
    zify [hak, h_dim_bound] at hrn
    zify [hab]
    linear_combination hrn

end height_comparison_framework
