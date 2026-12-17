module
public import Proofs.field_extension_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open MvPolynomial Finset

namespace valuation_ring_hom_properties_2

theorem approximation_monotone_in_degree_approximation_ring_operations {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : bounded_dependence_with_constant g y x)
    (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, kernel_nonzero, ⟨total_coeff_degree, hsum⟩, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h
  exact ⟨H, kernel_nonzero, ⟨total_coeff_degree.trans hg, hsum.trans (Nat.pow_le_pow_right two_pos hg)⟩, homogeneous_form_eval_diophantine_approximation_main_2⟩

theorem gheight_support_bound {ι R : Type} [Fintype ι] [CommSemiring R] (P : MvPolynomial ι R) (D : ℕ)
    (hP : P.totalDegree ≤ D) : P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  have hle : ∀ d ∈ P.support, ∀ i, d i ≤ D := fun d hd i =>
    ((monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree P i)).trans hP
  calc P.support.card ≤ (univ : Finset (ι → Fin (D + 1))).card := by
        refine card_le_card_of_injOn (fun d i => (⟨min (d i) D, by omega⟩ : Fin (D + 1)))
          (fun _ _ => mem_coe.2 (mem_univ _)) ?_
        intro d hd d' hd' heq
        ext i
        have h := congrFun heq i
        simp only [Fin.mk.injEq] at h
        have h1 := hle d hd i
        have h2 := hle d' hd' i
        omega
    _ = (D + 1) ^ Fintype.card ι := by simp

variable {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F)

theorem val_agrees_with_phi_valuation_filtration_derivatives {x : K} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := by
  simp only [valuation_data_diophantine_approximation_framework_2.val, h, ↓reduceDIte]

theorem add_preserves_val {x x' : K} (h : x ∈ z.A) (h' : x' ∈ z.A) : z.val (x + x') = z.val x + z.val x' := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z h, val_agrees_with_phi_valuation_filtration_derivatives z h', val_agrees_with_phi_valuation_filtration_derivatives z (add_mem h h'), ← map_add]; rfl

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {x x' : K} (h : x ∈ z.A) (h' : x' ∈ z.A) : z.val (x * x') = z.val x * z.val x' := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z h, val_agrees_with_phi_valuation_filtration_derivatives z h', val_agrees_with_phi_valuation_filtration_derivatives z (mul_mem h h'), ← map_mul]; rfl

theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations : z.val 0 = 0 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (zero_mem _), ← map_zero z.φ]; rfl

theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations : z.val 1 = 1 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (one_mem _), ← map_one z.φ]; rfl

theorem val_preserves_nat_pow {x : K} (h : x ∈ z.A) (n : ℕ) : z.val (x ^ n) = z.val x ^ n := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z h, val_agrees_with_phi_valuation_filtration_derivatives z (pow_mem h n), ← map_pow]; rfl

theorem val_sum_on_A {α : Type} (s : Finset α) (f : α → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, add_preserves_val z (h a (mem_insert_self a s))
      (sum_mem fun i hi => h i (mem_insert_of_mem hi)), ih fun i hi => h i (mem_insert_of_mem hi)]

theorem val_finprod {α : Type} (s : Finset α) (f : α → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valuation_maps_one_to_one_valuation_ring_hom_and_derivations]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (h a (mem_insert_self a s))
      (prod_mem fun i hi => h i (mem_insert_of_mem hi)), ih fun i hi => h i (mem_insert_of_mem hi)]

theorem nonarchimedean_sum_bound_valuation_ring_hom_properties_6 {α : Type} (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) {M : ℝ} (hM : 0 ≤ M)
    (s : Finset α) (f : α → F) (h : ∀ i ∈ s, w (f i) ≤ M) : w (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (hw _ _).trans (max_le (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi)))

theorem power_le_bound {x M : ℝ} (m : ℕ) (hM : 1 ≤ M) (h : 1 < x → x ^ (m + 1) ≤ M * x ^ m) : x ≤ M := by
  by_contra hx
  replace hx := not_le.1 hx
  have h1 : 1 < x := hM.trans_lt hx
  have hp : 0 < x ^ m := pow_pos (zero_lt_one.trans h1) m
  have := h h1
  rw [pow_succ'] at this
  nlinarith [mul_lt_mul_of_pos_right hx hp]

theorem root_absval_eq_tail (w : AbsoluteValue F ℝ) (m : ℕ) (c : ℕ → F) (x : F)
    (h : x ^ (m + 1) + ∑ k ∈ range (m + 1), c k * x ^ k = 0) :
    w x ^ (m + 1) = w (∑ k ∈ range (m + 1), c k * x ^ k) := by
  rw [← map_pow, eq_neg_of_add_eq_zero_left h, w.map_neg]

theorem root_absval_bound (w : AbsoluteValue F ℝ) (n : ℕ) (c : ℕ → F) (x : F)
    (h : x ^ n + ∑ k ∈ range n, c k * x ^ k = 0) : w x ≤ max 1 (∑ k ∈ range n, w (c k)) := by
  obtain _ | m := n
  · simp at h
  refine power_le_bound m (le_max_left _ _) fun h1 => ?_
  rw [root_absval_eq_tail w m c x h]
  calc w (∑ k ∈ range (m + 1), c k * x ^ k) ≤ ∑ k ∈ range (m + 1), w (c k) * w x ^ m := by
        refine (w.sum_le _ _).trans (sum_le_sum fun k hk => ?_)
        rw [map_mul, map_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.1 (mem_range.1 hk)))
          (w.nonneg _)
    _ = (∑ k ∈ range (m + 1), w (c k)) * w x ^ m := by rw [sum_mul]
    _ ≤ max 1 (∑ k ∈ range (m + 1), w (c k)) * w x ^ m :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (w.nonneg _) _)

theorem root_absval_bound_nonarch (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) (n : ℕ) (c : ℕ → F) (x : F)
    (h : x ^ n + ∑ k ∈ range n, c k * x ^ k = 0) {M : ℝ} (hM : 1 ≤ M) (hc : ∀ k ∈ range n, w (c k) ≤ M) :
    w x ≤ M := by
  obtain _ | m := n
  · simp at h
  refine power_le_bound m hM fun h1 => ?_
  rw [root_absval_eq_tail w m c x h]
  refine nonarchimedean_sum_bound_valuation_ring_hom_properties_6 w hw (by positivity) _ _ fun k hk => ?_
  rw [map_mul, map_pow]
  exact mul_le_mul (hc k hk) (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.1 (mem_range.1 hk)))
    (pow_nonneg (w.nonneg _) _) (zero_le_one.trans hM)

theorem lift_is_pointwise_bounded {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : (G g + 1) ^ (g + 1) ≤ G' g ∧ G g ≤ G' g := by
  obtain ⟨⟨-, house_pow_le_pow_house⟩, is_match_at⟩ := hL
  have fiber_product_construction : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (house_pow_le_pow_house b)
  have h2 : G (G g) ≤ G' g := by
    have h_iterate_bound_26 : G^[99] g = G^[97] (G^[2] g) := Function.iterate_add_apply G 97 2 g
    have hle : id ≤ G^[97] := Function.id_le_iterate_of_id_le (fun b => (Nat.le_add_right b 2).trans (fiber_product_construction b)) 97
    exact (hle (G^[2] g)).trans (h_iterate_bound_26 ▸ is_match_at g)
  refine ⟨le_trans ?_ ((house_pow_le_pow_house (G g)).trans h2), le_trans ?_ h2⟩
  · calc (G g + 1) ^ (g + 1) ≤ (G g + 2) ^ (g + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by have := fiber_product_construction g; omega)
  · have := fiber_product_construction (G g); omega

end valuation_ring_hom_properties_2

open valuation_ring_hom_properties_2 in
theorem field_instance : valuation_ring_hom_properties_2 := by
  classical
  intro G G' hL hS E g γ ι _ _ c y ρ hc hy hρ hint
  obtain ⟨W, h_nat_degree_bound, total_coeff_degree, h_deg, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hS.2.2.2.2.2.2.2.2.2.2.1 E g γ ι c y ρ hc hy hρ hint
  obtain ⟨house_pow_le_pow_house, h_iso⟩ := lift_is_pointwise_bounded hL g
  set n := W.natDegree with hn
  set b : ℕ → (ι →₀ ℕ) → E.K := fun k a => ((W.coeff k).coeff a : E.K) with hb
  set S : Finset E.K := (range n).biUnion fun k => (W.coeff k).support.image (b k) with h_s_def_3
  set N : ℕ := ∑ k ∈ range n, (W.coeff k).support.card with card_def_x
  have hN : N + 1 ≤ (G g + 1) ^ (g + 1) := by
    have hX : 1 ≤ (G g + 1) ^ g := Nat.one_le_pow _ _ (by omega)
    have h_factorial_bound_3 : N ≤ n * (G g + 1) ^ g := by
      refine (sum_le_sum fun k _ => (gheight_support_bound _ _ (h_deg k).1).trans
        (Nat.pow_le_pow_right (by omega) hy.2.1)).trans ?_
      rw [sum_const, card_range, smul_eq_mul]
    calc N + 1 ≤ n * (G g + 1) ^ g + (G g + 1) ^ g := add_le_add h_factorial_bound_3 hX
      _ ≤ G g * (G g + 1) ^ g + (G g + 1) ^ g := by gcongr
      _ = (G g + 1) ^ (g + 1) := by rw [pow_succ]; ring
  have image_in_v : ∀ k ∈ range n, ∀ a ∈ (W.coeff k).support, b k a ∈ S := fun k hk a ha =>
    mem_biUnion.2 ⟨k, hk, mem_image_of_mem _ ha⟩
  refine ⟨S, ⟨(card_biUnion_le.trans (sum_le_sum fun k _ => card_image_le)).trans (by omega), fun x hx => ?_⟩,
    fun x hx => ?_, ?_⟩
  · obtain ⟨k, -, hx⟩ := mem_biUnion.1 hx
    obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    exact approximation_monotone_in_degree_approximation_ring_operations ((h_deg k).2 a) h_iso
  · obtain ⟨k, -, hx⟩ := mem_biUnion.1 hx
    obtain ⟨a, -, rfl⟩ := mem_image.1 hx
    exact SetLike.coe_mem _
  intro F _ z hSA hyA h_rho_eval_nonzero w μ hμ h_w_bound_5 witness_5
  have hrel : ρ ^ n + ∑ k ∈ range n, (∑ a ∈ (W.coeff k).support, b k a * ∏ i, y i ^ a i) * ρ ^ k = 0 := by
    have h := homogeneous_form_eval_diophantine_approximation_main_2
    rw [Polynomial.eval₂_eq_sum_range, sum_range_succ, ← hn, h_nat_degree_bound.coeff_natDegree, map_one, one_mul,
      add_comm] at h
    rw [← h]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_def, eval₂_eq', hb]
    rfl
  have h_monic_2 : ∀ a : ι →₀ ℕ, ∏ i, y i ^ a i ∈ z.A := fun a => prod_mem fun i _ => pow_mem (hyA i) _
  have bound_le_t : ∀ k ∈ range n, ∀ a ∈ (W.coeff k).support, b k a ∈ z.A := fun k hk a ha => hSA _ (image_in_v k hk a ha)
  have hermitian_matrix_eq : ∀ k ∈ range n, (∑ a ∈ (W.coeff k).support, b k a * ∏ i, y i ^ a i) ∈ z.A := fun k hk =>
    sum_mem fun a ha => mul_mem (bound_le_t k hk a ha) (h_monic_2 a)
  set cF : ℕ → F := fun k => ∑ a ∈ (W.coeff k).support, z.val (b k a) * ∏ i, z.val (y i) ^ a i with hcF
  have h_sum_eval_zero : z.val ρ ^ n + ∑ k ∈ range n, cF k * z.val ρ ^ k = 0 := by
    rw [← valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations z, ← hrel, add_preserves_val z (pow_mem h_rho_eval_nonzero n) (sum_mem fun k hk => mul_mem (hermitian_matrix_eq k hk) (pow_mem h_rho_eval_nonzero k)),
      val_preserves_nat_pow z h_rho_eval_nonzero, val_sum_on_A z _ _ fun k hk => mul_mem (hermitian_matrix_eq k hk) (pow_mem h_rho_eval_nonzero k)]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (hermitian_matrix_eq k hk) (pow_mem h_rho_eval_nonzero k), val_preserves_nat_pow z h_rho_eval_nonzero,
      val_sum_on_A z _ _ fun a ha => mul_mem (bound_le_t k hk a ha) (h_monic_2 a)]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (bound_le_t k hk a ha) (h_monic_2 a), val_finprod z _ _ fun i _ => pow_mem (hyA i) _]
    congr 1
    exact prod_congr rfl fun i _ => (val_preserves_nat_pow z (hyA i) _).symm
  have log_height_bound : ∀ k ∈ range n, ∀ a ∈ (W.coeff k).support,
      w (z.val (b k a) * ∏ i, z.val (y i) ^ a i) ≤ μ := by
    intro k hk a ha
    rw [map_mul, map_prod]
    calc w (z.val (b k a)) * ∏ i, w (z.val (y i) ^ a i) ≤ μ * 1 := by
          refine mul_le_mul (h_w_bound_5 _ (image_in_v k hk a ha)) (prod_le_one₀ (fun i _ => w.nonneg _) fun i _ => ?_)
            (prod_nonneg fun i _ => w.nonneg _) (zero_le_one.trans hμ)
          rw [map_pow]
          exact pow_le_one₀ (w.nonneg _) (witness_5 i)
      _ = μ := mul_one μ
  refine ⟨?_, fun hw => root_absval_bound_nonarch w hw n cF _ h_sum_eval_zero hμ fun k hk =>
    nonarchimedean_sum_bound_valuation_ring_hom_properties_6 w hw (zero_le_one.trans hμ) _ _ (log_height_bound k hk)⟩
  have hsum : ∑ k ∈ range n, w (cF k) ≤ N * μ := by
    calc ∑ k ∈ range n, w (cF k) ≤ ∑ k ∈ range n, ((W.coeff k).support.card : ℝ) * μ := by
          refine sum_le_sum fun k hk => (w.sum_le _ _).trans ((sum_le_sum (log_height_bound k hk)).trans ?_)
          rw [sum_const, nsmul_eq_mul]
      _ = N * μ := by rw [← sum_mul, card_def_x]; push_cast; rfl
  have three_n_le_gn : ((N : ℝ) + 1) ≤ G' g := by exact_mod_cast hN.trans house_pow_le_pow_house
  calc w (z.val ρ) ≤ max 1 (∑ k ∈ range n, w (cF k)) := root_absval_bound w n cF _ h_sum_eval_zero
    _ ≤ (N + 1) * μ := max_le (by nlinarith [N.cast_nonneg (α := ℝ)]) (by nlinarith)
    _ ≤ G' g * μ := mul_le_mul_of_nonneg_right three_n_le_gn (zero_le_one.trans hμ)

end bounded_height_framework.V.algebraic_independence_bounding.Field
