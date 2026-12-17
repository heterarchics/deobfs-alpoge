import Mathlib
import Proofs.weighted_zero_count

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace zero_count_main.A

open Submodule Matrix

noncomputable section

variable {ι κ : Type} {L L' : List (bracket_structure ι)} {α D D' : ℕ} {f g : bracket_structure ι}

theorem one_mem_V : 1 ∈ W L := subset_span (.inl (.inl rfl))
theorem co_output_in_cone (i : ι) : (fun x => x i) ∈ W L := subset_span (.inl (.inr ⟨i, rfl⟩))
theorem L_mem_WL (h : f ∈ L) : f ∈ W L := subset_span (.inr h)
theorem WL_le_of_generators {V : Submodule ℝ (bracket_structure ι)} (h1 : 1 ∈ V) (h2 : ∀ i, (fun x => x i) ∈ V) (h3 : ∀ f ∈ L, f ∈ V) : W L ≤ V :=
  span_le.2 (by rintro _ ((rfl | ⟨i, rfl⟩) | h); exacts [h1, h2 i, h3 _ h])
theorem up (h : D ≤ D') : W L ^ D ≤ W L ^ D' := pow_le_pow_right' (one_le.2 one_mem_V) h
theorem sub_2 (h : L ⊆ L') : W L ^ D ≤ W L' ^ D := pow_le_pow_left' (WL_le_of_generators one_mem_V co_output_in_cone fun _ hf => L_mem_WL (h hf)) D
theorem coeq_mem_span (c : ℝ) : (fun _ => c) ∈ W L ^ D := up D.zero_le ((pow_zero (W L)).ge (algebraMap_mem c))
theorem mul_mem_weierstrass_pow (hf : f ∈ W L ^ D) (hg : g ∈ W L ^ D') : f * g ∈ W L ^ (D + D') := pow_add (W L) D D' ▸ mul_mem_mul hf hg

def pre (T : (κ → ℝ) → ι → ℝ) : bracket_structure ι →ₐ[ℝ] bracket_structure κ := AlgHom.pi fun x => Pi.evalAlgHom ℝ _ (T x)

theorem pull_preserves_weierstrass (e : ι → κ) (h : f ∈ W L ^ D) : pull e f ∈ W (L.map (pull e)) ^ D :=
  have h1 : W L ≤ comap (pre (· ∘ e)).toLinearMap (W (L.map (pull e))) :=
    WL_le_of_generators one_mem_V (fun i => co_output_in_cone (e i)) fun _ hf => L_mem_WL (List.mem_map_of_mem hf)
  ((Submodule.map_pow (W L) (pre (· ∘ e)) D).trans_le (pow_le_pow_left' (map_le_iff_le_comap.2 h1) D))
    (mem_map_of_mem h)

variable [Fintype ι] [DecidableEq ι]

theorem fderiv_eq_partial_sum (f : bracket_structure ι) (x ξ : ι → ℝ) : ∑ j, ξ j * prime_span_is_prime j f x = fderiv ℝ f x ξ := by
  conv_rhs => rw [pi_eq_sum_univ' ξ, map_sum]
  simp only [map_smul, smul_eq_mul, prime_span_is_prime]

theorem pull_preserves_weierstrass_submodule [Fintype κ] [DecidableEq κ] (e : ι → κ) : ∀ {L : List (bracket_structure ι)}, chain_of_boxes α L → chain_of_boxes α (L.map (pull e))
  | [], _ => trivial
  | φ :: L, ⟨h1, h2, h3⟩ => by
    let T := (LinearMap.funLeft ℝ ℝ e).toContinuousLinearMap
    refine ⟨pull_preserves_weierstrass_submodule e h1, fun k => (h2 k).comp T.contDiff, fun k => ?_⟩
    rw [← List.map_cons]
    refine Set.mem_of_eq_of_mem (funext fun x => ?_)
      (sum_mem fun j (_ : j ∈ Finset.univ) => smul_mem _ (T (Pi.single k 1) j) (pull_preserves_weierstrass e (h3 j)))
    rw [Finset.sum_apply]
    exact (DFunLike.congr_fun (((h2 1).differentiable one_ne_zero _).hasFDerivAt.comp x T.hasFDerivAt).fderiv _).trans
      (fderiv_eq_partial_sum φ _ _).symm

omit [DecidableEq ι] in
theorem theta_function_properties_trace_identities_and_valuation_bounds.d (h : theta_function_properties_trace_identities_and_valuation_bounds f) (x : ι → ℝ) : DifferentiableAt ℝ f x := (h 1).differentiable one_ne_zero x
theorem partial_derivative_add_weierstrass_submodule (hf : theta_function_properties_trace_identities_and_valuation_bounds f) (hg : theta_function_properties_trace_identities_and_valuation_bounds g) (j : ι) : prime_span_is_prime j (f + g) = prime_span_is_prime j f + prime_span_is_prime j g :=
  funext fun x => DFunLike.congr_fun (fderiv_add (theta_function_properties_trace_identities_and_valuation_bounds.d hf x) (theta_function_properties_trace_identities_and_valuation_bounds.d hg x)) _
theorem det_pgpg_one_minus_p_mul (hf : theta_function_properties_trace_identities_and_valuation_bounds f) (hg : theta_function_properties_trace_identities_and_valuation_bounds g) (j : ι) : prime_span_is_prime j (f * g) = f * prime_span_is_prime j g + g * prime_span_is_prime j f :=
  funext fun x => DFunLike.congr_fun (fderiv_mul (theta_function_properties_trace_identities_and_valuation_bounds.d hf x) (theta_function_properties_trace_identities_and_valuation_bounds.d hg x)) _
omit [Fintype ι] in
theorem partial_derivative_const_zero (c : ℝ) (j : ι) : prime_span_is_prime j (fun _ => c) = 0 := funext fun x => by simp [prime_span_is_prime]

theorem partial_in_weierstrass (h : list_is_alpha_good α L) (hf : f ∈ W L ^ D) : theta_function_properties_trace_identities_and_valuation_bounds f ∧ ∀ j, prime_span_is_prime j f ∈ W L ^ (D + α) := by
  have h1 : ∀ g ∈ W L, theta_function_properties_trace_identities_and_valuation_bounds g ∧ ∀ j, prime_span_is_prime j g ∈ W L ^ α := fun g hg => by
    induction hg using span_induction with
    | mem g hg =>
      obtain (rfl | ⟨i, rfl⟩) | hg := hg
      exacts [⟨fun _ => contDiff_const, fun j => (partial_derivative_const_zero 1 j).symm ▸ zero_mem _⟩, ⟨fun _ => contDiff_apply .., fun j =>
        Set.mem_of_eq_of_mem (funext fun x => DFunLike.congr_fun (hasFDerivAt_apply i x).fderiv _) (coeq_mem_span _)⟩, h g hg]
    | zero => exact ⟨fun _ => contDiff_const, fun j => (partial_derivative_const_zero 0 j).symm ▸ zero_mem _⟩
    | add x y _ _ a b => exact ⟨fun k => (a.1 k).add (b.1 k), fun j => partial_derivative_add_weierstrass_submodule a.1 b.1 j ▸ add_mem (a.2 j) (b.2 j)⟩
    | smul c x _ a => exact ⟨fun k => (a.1 k).const_smul c, fun j => Set.mem_of_eq_of_mem
        (funext fun y => DFunLike.congr_fun (fderiv_const_smul (theta_function_properties_trace_identities_and_valuation_bounds.d a.1 y) c) _) (smul_mem _ c (a.2 j))⟩
  induction hf using Submodule.pow_induction_on_left' with
  | algebraMap c => exact ⟨fun _ => contDiff_const, fun j => (partial_derivative_const_zero c j).symm ▸ zero_mem _⟩
  | add x y i _ _ a b => exact ⟨fun k => (a.1 k).add (b.1 k), fun j => partial_derivative_add_weierstrass_submodule a.1 b.1 j ▸ add_mem (a.2 j) (b.2 j)⟩
  | mem_mul m hm i x hx a => exact ⟨fun k => ((h1 m hm).1 k).mul (a.1 k), fun j => det_pgpg_one_minus_p_mul (h1 m hm).1 a.1 j ▸ add_mem
      (up (by omega) (mul_mem_weierstrass_pow ((pow_one (W L)).ge hm) (a.2 j))) (up (by omega) (mul_mem_weierstrass_pow hx ((h1 m hm).2 j)))⟩

theorem co_y_x_fixed_by_l_and_pm (h : list_is_alpha_good α L) (H : ι → bracket_structure ι) (a : ι) (hH : ∀ i, i ≠ a → H i ∈ W L ^ D) : ∃ v : ι → bracket_structure ι,
    (∀ j, v j ∈ W L ^ (Fintype.card ι * (D + α))) ∧ (∀ i, i ≠ a → dvd_map v (H i) = 0) ∧
      ∀ f x, (structure_morphism (Function.update H a f) x ↔ dvd_map v f x ≠ 0) := by
  let M : Matrix ι ι (bracket_structure ι) := of fun i j => prime_span_is_prime j (H i)
  have e : ∀ f, dvd_map (Mᵀ.adjugate a) f = (M.updateRow a fun j => prime_span_is_prime j f).det := fun f =>
    (congrFun (cramer_eq_adjugate_mulVec Mᵀ _) a).symm.trans (cramer_transpose_apply ..)
  refine ⟨Mᵀ.adjugate a, fun j => ?_, fun i hi => (e _).trans (det_updateRow_eq_zero hi), fun f x => ?_⟩
  · rw [← adjugate_transpose, transpose_apply, adjugate_apply, det_apply]
    refine sum_mem fun σ _ => zsmul_mem (up (by simp) (SetLike.prod_mem_graded (fun n => W L ^ n)
      (fun _ => D + α) _ fun i _ => ?_)) _
    rw [updateRow_apply, Pi.single_apply]
    split_ifs with h1
    exacts [coeq_mem_span 1, coeq_mem_span 0, (partial_in_weierstrass h (hH _ h1)).2 i]
  rw [e, ← Pi.evalRingHom_apply (fun _ => ℝ) x (det _), RingHom.map_det, Ne, ← exists_mulVec_eq_zero_iff, not_exists]
  refine forall_congr' fun ξ => ?_
  rw [not_and', not_not, funext_iff (f := _ *ᵥ _)]
  refine imp_congr_left (forall_congr' fun i => Eq.congr_left ((fderiv_eq_partial_sum ..).symm.trans
    (Finset.sum_congr rfl fun j _ => ?_)))
  by_cases h1 : i = a <;> simp [updateRow_apply, h1, M, mul_comm]

theorem number_field_extension_bound_main : master_axioms := by
  refine ⟨fun ι _ _ L α D => ⟨fun _ => up, fun _ => ⟨sub_2 (List.subset_append_left ..), sub_2 (List.subset_append_right ..)⟩,
    fun _ e _ => pull_preserves_weierstrass e, fun φ f hf => ?_, fun G hG => ?_, fun v f x => (Finset.sum_apply ..).trans (fderiv_eq_partial_sum ..),
    fun h => ⟨?_, fun _ h' => ?_, fun L' h' => ?_, fun _ _ _ e => pull_preserves_weierstrass_submodule e h⟩, fun h => ⟨fun _ => partial_in_weierstrass h, co_y_x_fixed_by_l_and_pm h⟩⟩,
    fun A B P Q r h ⟨a, ha⟩ => ?_, fun a b x y => ⟨?_, fun h h' => ?_, fun h => ?_⟩⟩
  · obtain ⟨f', h1, rfl⟩ := ((pow_le_pow_left' (WL_le_of_generators (L := φ :: L) (V := map _ _) ⟨1, one_mem_V, rfl⟩
      (fun i => ⟨_, co_output_in_cone (some i), rfl⟩)
      (List.forall_mem_cons.2 ⟨⟨_, co_output_in_cone none, rfl⟩, fun g hg => ⟨_, L_mem_WL (List.mem_map_of_mem hg), rfl⟩⟩)) D).trans_eq
        (Submodule.map_pow (W (L.map (pull some))) (pre fun x o => o.elim (φ x) x) D).symm) hf
    exact ⟨f', h1, fun _ => rfl⟩
  · exact Set.mem_of_eq_of_mem (funext fun x => by simp [MvPolynomial.eval_eq]) (sum_mem fun d (hd : d ∈ G.support) =>
      smul_mem _ (G.coeff d) (up ((MvPolynomial.le_totalDegree hd).trans hG) (SetLike.prod_mem_graded (fun n => W L ^ n)
        d _ fun i (_ : i ∈ d.support) => pow_mem_pow _ (co_output_in_cone i) _)))
  · induction L with
    | nil => exact List.forall_mem_nil _
    | cons φ L ih => exact List.forall_mem_cons.2 ⟨h.2, fun g hg => ⟨(ih h.1 g hg).1, fun j =>
        sub_2 (List.subset_cons_self ..) ((ih h.1 g hg).2 j)⟩⟩
  · induction L with
    | nil => trivial
    | cons φ L ih => exact ⟨ih h.1, h.2.1, fun j => up h' (h.2.2 j)⟩
  · induction L with
    | nil => exact h'
    | cons φ L ih => exact ⟨ih h.1, h.2.1, fun j => sub_2 (List.cons_subset_cons φ (List.subset_append_left L L')) (h.2.2 j)⟩
  · classical
    obtain ⟨b, hb, hm⟩ := Q.exists_max_image (fun b => (P.filter (r · b)).card) ((h a ha).imp fun _ h => h.1)
    refine ⟨b, hb, _, ⟨Finset.filter_subset _ _, ?_⟩, fun a ha => (Finset.mem_filter.1 ha).2⟩
    exact_mod_cast (Finset.card_le_card fun a ha => Finset.mem_biUnion.2 ((h a ha).imp fun b h =>
      ⟨h.1, Finset.mem_filter.2 ⟨ha, h.2⟩⟩)).trans (Finset.card_biUnion_le_card_mul _ _ _ hm)
  · induction a with
    | zero => rw [Nat.zero_add]; rfl
    | succ a ih => rw [Nat.succ_add]; exact congrArg (2 ^ ·) ih
  · refine (monotone_nat_of_le_succ (f := (iterated_power_tower_bounded_height_finiteness · x)) (fun _ => Nat.lt_two_pow_self.le) h).trans ?_
    clear h
    induction b with
    | zero => exact h'
    | succ b ih => exact Nat.pow_le_pow_right two_pos ih
  · induction x, h using Nat.le_induction with
    | base => norm_num
    | succ x h ih =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      refine le_trans ?_ (Nat.mul_le_mul_right 2 ih)
      ring_nf; omega

end

end zero_count_main.A
