import Proofs.iterated_derivative_taylor

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.weight_diagonal_matrix
open Matrix MvPolynomial Filter Topology Metric
variable {s N i : ℕ} {A : algebraic_element s → Fin s → algebraic_element s} {p : algebraic_element s} {f g : algebraic_element s → ℂ}

theorem primrec_fst_of_tuple (l l' : List (Fin s)) (f : algebraic_element s → ℂ) : downward_map A (l ++ l') f = downward_map A l (downward_map A l' f) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (fun g p => fderiv ℂ g p (A p a)) ih
theorem gamma_component_divisibility (h : f =ᶠ[𝓝 p] g) (l : List (Fin s)) : downward_map A l f =ᶠ[𝓝 p] downward_map A l g := by
  induction l with
  | nil => exact h
  | cons a l ih => exact (ih.fderiv (𝕜 := ℂ)).mono fun x e => DFunLike.congr_fun e _
theorem analytic (hA : AnalyticAt ℂ A p) (hf : AnalyticAt ℂ f p) (l : List (Fin s)) : AnalyticAt ℂ (downward_map A l f) p := by
  induction l with
  | nil => exact hf
  | cons a l ih => exact (ih.fderiv.contDiffAt.clm_apply (n := ⊤) (analyticAt_pi_iff.1 hA a).contDiffAt).analyticAt
theorem finset_product_norm_ratio {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : algebraic_element s → F} (hf : AnalyticAt ℂ f p) :
    ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x := hf.eventually_analyticAt.mono fun _ h => h.differentiableAt
theorem linear_combination_of_evaluations {ι : Type} (T : Finset ι) (c : ι → ℂ) {f : ι → algebraic_element s → ℂ} (hA : AnalyticAt ℂ A p) (hf : ∀ j ∈ T, AnalyticAt ℂ (f j) p)
    (l : List (Fin s)) : downward_map A l (fun w => ∑ j ∈ T, c j * f j w) =ᶠ[𝓝 p] fun w => ∑ j ∈ T, c j * downward_map A l (f j) w := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    filter_upwards [ih.fderiv (𝕜 := ℂ), (eventually_all_finset T).2 fun j m => finset_product_norm_ratio (analytic hA (hf j m) l)] with x e d
    refine (DFunLike.congr_fun e _).trans ?_
    rw [fderiv_fun_sum fun j m => (d j m).const_mul _, ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j m => by rw [fderiv_const_mul (d j m)]; rfl
theorem add (hA : AnalyticAt ℂ A p) (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (l : List (Fin s)) :
    downward_map A l (fun w => f w + g w) p = downward_map A l f p + downward_map A l g p := by
  simpa using (linear_combination_of_evaluations Finset.univ (fun _ => 1) (f := ![f, g]) hA (by simp [hf, hg]) l).self_of_nhds
theorem hasDeriv_mul_eventuallyEq (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (a : Fin s) :
    downward_map A [a] (fun w => f w * g w) =ᶠ[𝓝 p] fun w => downward_map A [a] f w * g w + f w * downward_map A [a] g w := by
  filter_upwards [finset_product_norm_ratio hf, finset_product_norm_ratio hg] with x d e
  show fderiv ℂ (fun w => f w * g w) x (A x a) = fderiv ℂ f x (A x a) * g x + f x * fderiv ℂ g x (A x a)
  rw [fderiv_fun_mul d e, add_comm, mul_comm]; rfl
theorem continuousLinearMap_expand (L : algebraic_element N →L[ℂ] ℂ) (v : algebraic_element N) : L v = ∑ j, L (Pi.single j 1) * v j := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]
theorem error_bound_for_injective_evaluation {z : algebraic_element s → algebraic_element N} {F : algebraic_element N → ℂ} (hz : AnalyticAt ℂ z p) (hF : AnalyticAt ℂ F (z p)) (c : algebraic_element N) (a : Fin s) :
    downward_map A [a] (fun w => F (z w)) =ᶠ[𝓝 p] fun w => ∑ j, downward_map (constant_direction_field N) [j] F (z w) * downward_map A [a] (fun w => z w j - c j) w := by
  filter_upwards [finset_product_norm_ratio hz, hz.continuousAt.eventually (finset_product_norm_ratio hF)] with x d e
  show fderiv ℂ (F ∘ z) x (A x a) = ∑ j, fderiv ℂ F (z x) (Pi.single j 1) * fderiv ℂ (fun w => z w j - c j) x (A x a)
  rw [fderiv_comp x e d, ContinuousLinearMap.comp_apply, continuousLinearMap_expand]
  exact Finset.sum_congr rfl fun j _ => by rw [fderiv_sub_const, fderiv_apply d]; rfl
theorem perm_2 (hf : AnalyticAt ℂ f p) {l l' : List (Fin s)} (h : l.Perm l') : downward_map (constant_direction_field s) l f =ᶠ[𝓝 p] downward_map (constant_direction_field s) l' f := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact gamma_component_divisibility ih [a]
  | swap a b l =>
    filter_upwards [(analytic (A := constant_direction_field s) analyticAt_const hf l).eventually_analyticAt] with x e
    have k : ∀ a b, downward_map (constant_direction_field s) (b :: a :: l) f x = fderiv ℂ (fderiv ℂ (downward_map (constant_direction_field s) l f)) x (Pi.single b 1) (Pi.single a 1) :=
      fun a b => (DFunLike.congr_fun (fderiv_clm_apply e.fderiv.differentiableAt (differentiableAt_const (Pi.single a 1)))
        (Pi.single b 1)).trans (by simp)
    rw [k, k]
    exact e.contDiffAt.isSymmSndFDerivAt le_rfl _ _
  | trans _ _ a b => exact a.trans b
variable {x y : ℝ}
theorem analyticNormBound_base : iterated_derivative_norm_bound A 0 f p x ↔ ‖f p‖ ≤ x :=
  ⟨fun h => h [] le_rfl, fun h l e => by rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 e)]; exact h⟩
theorem analyticNormBound_succ : iterated_derivative_norm_bound A (i + 1) f p x ↔ ‖f p‖ ≤ x ∧ ∀ a, iterated_derivative_norm_bound A i (downward_map A [a] f) p x := by
  refine ⟨fun h => ⟨h [] (Nat.zero_le _), fun a l e => primrec_fst_of_tuple l [a] f ▸ h (l ++ [a]) (by simpa using e)⟩, fun h l e => ?_⟩
  induction l using List.reverseRecOn with
  | nil => exact h.1
  | append_singleton l a _ => rw [primrec_fst_of_tuple]; exact h.2 a l (by simpa using e)
theorem analyticNormBound_congr (e : f =ᶠ[𝓝 p] g) (h : iterated_derivative_norm_bound A i g p x) : iterated_derivative_norm_bound A i f p x := fun l a => by rw [(gamma_component_divisibility e l).self_of_nhds]; exact h l a
theorem analyticNormBound_mul (hA : AnalyticAt ℂ A p) (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (a : iterated_derivative_norm_bound A i f p x) (b : iterated_derivative_norm_bound A i g p y) :
    iterated_derivative_norm_bound A i (fun w => f w * g w) p (2 ^ i * (x * y)) := by
  have k : ‖f p * g p‖ ≤ x * y := norm_mul_le_of_le (a [] (Nat.zero_le _)) (b [] (Nat.zero_le _))
  induction i generalizing f g with
  | zero => exact analyticNormBound_base.2 (k.trans_eq (by simp))
  | succ i ih =>
    refine analyticNormBound_succ.2 ⟨k.trans (le_mul_of_one_le_left ((norm_nonneg _).trans k) (one_le_pow₀ one_le_two)),
      fun c => analyticNormBound_congr (hasDeriv_mul_eventuallyEq hf hg c) fun l e => ?_⟩
    rw [add hA ((analytic hA hf _).fun_mul hg) (hf.fun_mul (analytic hA hg _)), pow_succ', mul_assoc, two_mul]
    exact norm_add_le_of_le (ih (analytic hA hf _) hg ((analyticNormBound_succ.1 a).2 c) (fun l e => b l (e.trans i.le_succ))
      (norm_mul_le_of_le (a [c] (by simp)) (b [] (Nat.zero_le _))) l e) (ih hf (analytic hA hg _) (fun l e => a l (e.trans i.le_succ))
        ((analyticNormBound_succ.1 b).2 c) (norm_mul_le_of_le (a [] (Nat.zero_le _)) (b [c] (by simp))) l e)

end almost_complex_lattice_automorphic.Z.weight_diagonal_matrix
