module
public import Proofs.height_reduction_transfer

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.dual_extension_main_theorem
open diophantine_approximation_height_bounds MvPolynomial

private def sum_abs_coeff {σ : Type} (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem sum_abs_coeff_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    sum_abs_coeff (P + Q) ≤ sum_abs_coeff P + sum_abs_coeff Q := by
  classical
  unfold sum_abs_coeff
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = _ := by
        rw [Finset.sum_add_distrib,
          ← Finset.sum_subset Finset.subset_union_left fun a _ ha => by simp_all,
          ← Finset.sum_subset Finset.subset_union_right fun a _ ha => by simp_all]

private theorem sum_abs_coeff_finset_sum_le {ι σ : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_abs_coeff (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_abs_coeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_abs_coeff]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (sum_abs_coeff_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem sum_abs_coeff_monomial_le {σ : Type} (s : σ →₀ ℕ) (a : ℤ) :
    sum_abs_coeff (monomial s a) ≤ a.natAbs := by
  classical
  by_cases ha : a = 0
  · simp [sum_abs_coeff, ha]
  · simp [sum_abs_coeff, support_monomial, ha]

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem height_rename_algebraic_independence_bounding {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ)
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g (rename f P) := by
  refine ⟨(totalDegree_rename_le f P).trans hP.1, le_trans ?_ hP.2⟩
  have hsum : rename f P = ∑ d ∈ P.support, monomial (d.mapDomain f) (P.coeff d) := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, rename_monomial]
  change sum_abs_coeff (rename f P) ≤ sum_abs_coeff P
  rw [hsum]
  exact (sum_abs_coeff_finset_sum_le _ _).trans (Finset.sum_le_sum fun d _ => sum_abs_coeff_monomial_le _ _)

private theorem height_partial_derivative_algebraic_independence_bounding {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P)
    (i : σ) : main_estimates_and_descent (2 * g) (pderiv i P) := by
  classical
  have hsum : pderiv i P =
      ∑ d ∈ P.support, monomial (d - Finsupp.single i 1) (P.coeff d * d i) := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, pderiv_monomial]
  have total_coeff_degree : ∀ d ∈ P.support, d.degree ≤ g := fun d hd => (le_totalDegree hd).trans hP.1
  rw [hsum]
  refine ⟨totalDegree_finsetSum_le fun d hd => ?_, ?_⟩
  · exact (totalDegree_monomial_le _ _).trans
      (((Finsupp.degree_mono tsub_le_self).trans (total_coeff_degree d hd)).trans (by omega))
  · change sum_abs_coeff _ ≤ _
    calc sum_abs_coeff _ ≤ ∑ d ∈ P.support, (P.coeff d).natAbs * g := by
          refine (sum_abs_coeff_finset_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
          refine (sum_abs_coeff_monomial_le _ _).trans ?_
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((Finsupp.le_degree i d).trans (total_coeff_degree d hd))
      _ = sum_abs_coeff P * g := (Finset.sum_mul ..).symm
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hP.2 g.lt_two_pow_self.le
      _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

private theorem iterated_pderiv_bound_height_reduction_main_theorem {σ β : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : main_estimates_and_descent g P) (φ : β → σ) (ℓ : List β) :
    main_estimates_and_descent (2 ^ ℓ.length * g) (ℓ.foldr (fun i Q => pderiv (φ i) Q) P) := by
  induction ℓ with
  | nil => simpa using hP
  | cons i ℓ ih =>
    rw [List.foldr_cons, List.length_cons, pow_succ, mul_comm (2 ^ _) 2, mul_assoc]
    exact height_partial_derivative_algebraic_independence_bounding ih _

private theorem lift_succ_le {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    2 ^ g * (g + 2) ^ (g + 2) ≤ G' g := by
  have h₁ := hG.1.2 g
  have h₂ : 2 ^ g ≤ (g + 2) ^ (g + 2) :=
    (Nat.pow_le_pow_left (by omega) g).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hle : g ≤ G g := ((Nat.le_self_pow (by omega) (g + 2)).trans' (by omega)).trans h₁
  have hB : G g * G g ≤ G (G g) :=
    calc G g * G g ≤ (G g + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (G g) := hG.1.2 _
  have is_match_at : G^[2] g ≤ G^[99] g := hG.1.1.monotone_iterate_of_le_map hle (by norm_num)
  calc 2 ^ g * (g + 2) ^ (g + 2) ≤ G g * G g := Nat.mul_le_mul (h₂.trans h₁) h₁
    _ ≤ G^[2] g := hB
    _ ≤ G' g := is_match_at.trans (hG.2 g)

private theorem aeval_commutes_with_pderiv_height_reduction_main_theorem {α β F : Type} [Field F] (f : α → F)
    (K : MvPolynomial (β ⊕ α) ℤ) (ℓ : List β) :
    aeval (Sum.elim X (C ∘ f)) (ℓ.foldr (fun i Q => pderiv (Sum.inl i) Q) K) =
      ℓ.foldr (fun i Q => pderiv i Q) (aeval (Sum.elim X (C ∘ f)) K : MvPolynomial β F) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => rw [List.foldr_cons, List.foldr_cons, aeval_sumElim_pderiv_inl, ih]

private theorem aeval_aeval_compose_iterated_pderiv_height {α β F : Type} [Field F] (f : α → F) (x : β → F)
    (K : MvPolynomial (β ⊕ α) ℤ) :
    aeval x (aeval (Sum.elim X (C ∘ f)) K : MvPolynomial β F) = aeval (Sum.elim x f) K := by
  rw [← aeval_sumElim (S := F) (T := F)]
  rfl

private theorem aeval_rename_commute_height_reduction_main_theorem {σ γ F : Type} [Field F] {T : Finset σ} (c : γ → F)
    (D : MvPolynomial (T ⊕ γ) ℤ) :
    aeval (Sum.elim (fun j => C (c j)) X) (rename (Sum.elim (Sum.inr ∘ Subtype.val) Sum.inl) D) =
      rename Subtype.val (aeval (Sum.elim X (C ∘ c)) D : MvPolynomial T F) := by
  induction D using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k h => cases k <;> simp [h]

private theorem aeval_sum_alg_equiv_eq_map {α β F : Type} [Field F] (f : α → F)
    (K : MvPolynomial (β ⊕ α) ℤ) :
    (aeval (Sum.elim X (C ∘ f)) K : MvPolynomial β F) =
      map (aeval f).toRingHom (sumAlgEquiv ℤ β α K) := by
  induction K using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k h => cases k <;> simp [h]

private theorem sumAlgEquiv_coeff_coeff_algebraic_independence_bounding {S₁ S₂ : Type} (p : MvPolynomial (S₁ ⊕ S₂) ℤ)
    (a : S₁ →₀ ℕ) (b : S₂ →₀ ℕ) :
    ((sumAlgEquiv ℤ S₁ S₂ p).coeff a).coeff b = p.coeff (Finsupp.sumElim a b) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    obtain ⟨m₁, m₂, rfl⟩ : ∃ m₁ m₂, m = Finsupp.sumElim m₁ m₂ :=
      ⟨_, _, (Finsupp.comapDomain_sumElim_comapDomain m).symm⟩
    have key : m₁.sumElim m₂ = a.sumElim b ↔ m₁ = a ∧ m₂ = b := by
      simp [Finsupp.ext_iff, Sum.forall]
    simp only [sumAlgEquiv, AlgEquiv.trans_apply]
    rw [show (monomial _ c : MvPolynomial (S₁ ⊕ S₂) ℤ) = AddMonoidAlgebra.single _ c from rfl]
    simp only [AddMonoidAlgebra.domCongr_single, Finsupp.sumFinsuppAddEquivProdFinsupp_apply,
      Finsupp.comapDomain_inl_sumElim, Finsupp.comapDomain_inr_sumElim,
      AddMonoidAlgebra.curryAlgEquiv_single]
    rw [show (AddMonoidAlgebra.single m₁ (AddMonoidAlgebra.single m₂ c) :
      MvPolynomial S₁ (MvPolynomial S₂ ℤ)) = monomial m₁ (monomial m₂ c) from rfl,
      show (AddMonoidAlgebra.single (m₁.sumElim m₂) c : MvPolynomial (S₁ ⊕ S₂) ℤ) =
        monomial (m₁.sumElim m₂) c from rfl, coeff_monomial, coeff_monomial]
    simp only [key]
    by_cases h₁ : m₁ = a <;> by_cases h₂ : m₂ = b <;> simp [h₁, h₂, coeff_monomial]
  | add p q hp hq => simp [hp, hq]

private theorem sum_elim_degree_add {S₁ S₂ : Type} (a : S₁ →₀ ℕ) (b : S₂ →₀ ℕ) :
    (Finsupp.sumElim a b).degree = a.degree + b.degree := by
  change ((Finsupp.sumElim a b).sum fun _ e => e) = (a.sum fun _ e => e) + b.sum fun _ e => e
  rw [Finsupp.sum_sumElim]
  rfl

private theorem aeval_substitution_total_degree_bound {α β F : Type} [Field F] (f : α → F)
    (K : MvPolynomial (β ⊕ α) ℤ) :
    (aeval (Sum.elim X (C ∘ f)) K : MvPolynomial β F).totalDegree ≤ K.totalDegree := by
  rw [aeval_sum_alg_equiv_eq_map]
  refine (Finset.sup_mono (support_map_subset _ _)).trans (Finset.sup_le fun b hb => ?_)
  obtain ⟨a, ha⟩ := ne_zero_iff.1 (mem_support_iff.1 hb)
  rw [sumAlgEquiv_coeff_coeff_algebraic_independence_bounding] at ha
  exact ((Nat.le_add_right _ _).trans_eq (sum_elim_degree_add b a).symm).trans
    (le_totalDegree (mem_support_iff.2 ha))

private theorem vanishing_descent_to_alpha {α β F : Type} [Field F] {g : ℕ} (f : α → F)
    (K : MvPolynomial (β ⊕ α) ℤ) (hK : K ≠ 0) (hb : main_estimates_and_descent g K)
    (h0 : (aeval (Sum.elim X (C ∘ f)) K : MvPolynomial β F) = 0) :
    ∃ h : MvPolynomial α ℤ, h ≠ 0 ∧ main_estimates_and_descent g h ∧ aeval f h = 0 := by
  classical
  have hQ : sumAlgEquiv ℤ β α K ≠ 0 := fun h =>
    hK ((sumAlgEquiv ℤ β α).injective (h.trans (map_zero _).symm))
  obtain ⟨b, hb'⟩ := ne_zero_iff.1 hQ
  have hcoeff := sumAlgEquiv_coeff_coeff_algebraic_independence_bounding K b
  have hmem : ∀ a ∈ ((sumAlgEquiv ℤ β α K).coeff b).support, Finsupp.sumElim b a ∈ K.support :=
    fun a ha => mem_support_iff.2 (hcoeff a ▸ mem_support_iff.1 ha)
  refine ⟨_, hb', ⟨Finset.sup_le fun a ha => ?_, ?_⟩, ?_⟩
  · exact ((Nat.le_add_left _ _).trans_eq (sum_elim_degree_add b a).symm).trans
      ((le_totalDegree (hmem a ha)).trans hb.1)
  · have hinj : Function.Injective (Finsupp.sumElim (γ := ℕ) b (β := α)) := fun a a' h => by
      simpa using congrArg (fun m => Finsupp.comapDomain Sum.inr m Sum.inr_injective.injOn) h
    refine le_trans ?_ hb.2
    calc ∑ a ∈ ((sumAlgEquiv ℤ β α K).coeff b).support,
          (((sumAlgEquiv ℤ β α K).coeff b).coeff a).natAbs
        = ∑ m ∈ ((sumAlgEquiv ℤ β α K).coeff b).support.image (Finsupp.sumElim b),
            (K.coeff m).natAbs := by
          rw [Finset.sum_image fun a _ a' _ h => hinj h]
          simp only [hcoeff]
      _ ≤ ∑ m ∈ K.support, (K.coeff m).natAbs :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 hmem)
  · have := congrArg (fun p : MvPolynomial β F => p.coeff b) h0
    simpa [aeval_sum_alg_equiv_eq_map, coeff_map] using this

private theorem pderiv_elimination_step (cut : main_sieve_estimate) {σ γ F : Type} [Fintype σ] [DecidableEq σ]
    [Field F] [CharZero F] (c : γ → F) (T : Finset σ) (R : σ → MvPolynomial (γ ⊕ σ) ℤ)
    (t : σ → F)
    (hT : jacobian_nondegeneracy_algebraic_independence_bounding T (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (R i) : MvPolynomial σ F)) t)
    (K : MvPolynomial (T ⊕ γ) ℤ) (hK : (aeval (Sum.elim X (C ∘ c)) K : MvPolynomial T F) ≠ 0)
    (h_bound_product : aeval (Sum.elim (fun i : T => t i) c) K = 0) :
    ∃ (ℓ : List T) (j : T),
      ℓ.length ≤ (aeval (Sum.elim X (C ∘ c)) K : MvPolynomial T F).totalDegree ∧
      jacobian_nondegeneracy_algebraic_independence_bounding (T.erase j) (fun i => (aeval (Sum.elim (fun j => C (c j)) X)
        (Function.update R j (rename (Sum.elim (Sum.inr ∘ Subtype.val) Sum.inl)
          (ℓ.foldr (fun i Q => pderiv (Sum.inl i) Q) K)) i) : MvPolynomial σ F)) t := by
  obtain ⟨ℓ, j, hℓ, he⟩ := cut σ F F T _ t (aeval (Sum.elim X (C ∘ c)) K) hT
    (by rwa [Algebra.algebraMap_self, map_id]) (by rwa [aeval_aeval_compose_iterated_pderiv_height])
  refine ⟨ℓ, j, hℓ, ?_⟩
  convert he using 2 with i
  rcases eq_or_ne i j with rfl | hi
  · rw [Function.update_self, Function.update_self, aeval_rename_commute_height_reduction_main_theorem, aeval_commutes_with_pderiv_height_reduction_main_theorem]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi]

private theorem disj_sum_solution_lift {γ E F : Type} [Fintype γ] [Fintype E] [Field F] {U : Finset γ}
    {H : γ → MvPolynomial γ ℤ} {c : γ → F} (d : E → F) (h : jacobian_nondegeneracy_algebraic_independence_bounding U H c) :
    jacobian_nondegeneracy_algebraic_independence_bounding (U.disjSum Finset.univ) (Sum.elim (fun j => rename Sum.inl (H j)) 0)
      (Sum.elim c d) := by
  refine ⟨?_, fun v fatou_component h_linear_map_3 => ?_⟩
  · rintro (j | e) hj
    · rw [Finset.inl_mem_disjSum] at hj
      simpa [aeval_rename] using h.1 j hj
    · simp at hj
  · have hw : (fun l => v (Sum.inl l)) = 0 := h.2 _ (fun l hl => fatou_component _ (by simpa using hl))
      fun j hj => by
        have := h_linear_map_3 (Sum.inl j) (by simpa using hj)
        rw [Fintype.sum_sum_type] at this
        simpa [pderiv_rename Sum.inl_injective, aeval_rename,
          fatou_component (Sum.inr _) (by simp)] using this
    funext l
    rcases l with l | e
    · exact congrFun hw l
    · exact fatou_component _ (by simp)

private def finsupp_of_bounded_function_height_reduction_main_theorem {τ : Type} [Finite τ] {g : ℕ} (e : τ → Fin (g + 1)) : τ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)

private def interpolation_polynomial_height_reduction_main_theorem (γ τ : Type) [Fintype τ] [DecidableEq τ] (g : ℕ) :
    MvPolynomial (τ ⊕ (γ ⊕ (τ → Fin (g + 1)))) ℤ :=
  ∑ e, rename Sum.inl (monomial (finsupp_of_bounded_function_height_reduction_main_theorem e) 1) * X (Sum.inr (Sum.inr e))

private theorem coeff_decomposition_bounded_degree {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F] {g : ℕ}
    (P : MvPolynomial τ F) (hP : P.totalDegree ≤ g) :
    ∑ e : τ → Fin (g + 1), monomial (finsupp_of_bounded_function_height_reduction_main_theorem e) (P.coeff (finsupp_of_bounded_function_height_reduction_main_theorem e)) = P := by
  classical
  have hinj : Function.Injective (finsupp_of_bounded_function_height_reduction_main_theorem (g := g) (τ := τ)) := fun e e' h =>
    funext fun i => Fin.ext (by simpa [finsupp_of_bounded_function_height_reduction_main_theorem] using DFunLike.congr_fun h i)
  rw [← Finset.sum_image (f := fun d => monomial d (P.coeff d)) fun e _ e' _ h => hinj h]
  conv_rhs => rw [P.as_sum]
  refine (Finset.sum_subset (fun d hd => ?_) fun d _ hd => ?_).symm
  · have hd' : ∀ i, d i < g + 1 := fun i =>
      Nat.lt_succ_of_le ((Finsupp.le_degree i d).trans ((le_totalDegree hd).trans hP))
    refine Finset.mem_image.2 ⟨fun i => ⟨d i, hd' i⟩, Finset.mem_univ _, ?_⟩
    ext i
    simp [finsupp_of_bounded_function_height_reduction_main_theorem]
  · simp [notMem_support_iff.1 hd]

private theorem interpolation_via_aeval {γ τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]
    {g : ℕ} (c : γ → F) (P : MvPolynomial τ F) (hP : P.totalDegree ≤ g) :
    (aeval (Sum.elim X (C ∘ Sum.elim c fun e => P.coeff (finsupp_of_bounded_function_height_reduction_main_theorem e)))
      (interpolation_polynomial_height_reduction_main_theorem γ τ g) : MvPolynomial τ F) = P := by
  conv_rhs => rw [← coeff_decomposition_bounded_degree P hP]
  simp only [interpolation_polynomial_height_reduction_main_theorem, map_sum, map_mul, aeval_rename, aeval_X]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [monomial_eq, mul_comm]

private theorem interpolation_polynomial_complexity_bound {γ τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (hτ : Fintype.card τ ≤ g) : main_estimates_and_descent ((g + 2) ^ (g + 2)) (interpolation_polynomial_height_reduction_main_theorem γ τ g) := by
  classical
  have house_pow_le_pow_house : (g + 1) ^ Fintype.card τ ≤ (g + 2) ^ (g + 2) :=
    (Nat.pow_le_pow_right (by omega) hτ).trans
      ((Nat.pow_le_pow_left (by omega) g).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  refine ⟨totalDegree_finsetSum_le fun e _ => ?_, ?_⟩
  · have total_coeff_degree : (finsupp_of_bounded_function_height_reduction_main_theorem e).degree ≤ g * g := by
      rw [Finsupp.degree_eq_sum]
      calc ∑ i, finsupp_of_bounded_function_height_reduction_main_theorem e i ≤ ∑ _i : τ, g :=
            Finset.sum_le_sum fun i _ => by simpa [finsupp_of_bounded_function_height_reduction_main_theorem] using Nat.lt_succ_iff.1 (e i).2
        _ = Fintype.card τ * g := by simp
        _ ≤ g * g := Nat.mul_le_mul_right _ hτ
    calc _ ≤ (finsupp_of_bounded_function_height_reduction_main_theorem e).degree + 1 := by
          refine (totalDegree_mul _ _).trans ?_
          rw [totalDegree_X]
          exact Nat.add_le_add_right
            ((totalDegree_rename_le _ _).trans (totalDegree_monomial_le _ _)) 1
      _ ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  · change sum_abs_coeff _ ≤ _
    calc _ ≤ ∑ _e : τ → Fin (g + 1), 1 := (sum_abs_coeff_finset_sum_le _ _).trans
          (Finset.sum_le_sum fun e _ => by
            rw [rename_monomial, X, monomial_mul_monomial, one_mul]
            exact sum_abs_coeff_monomial_le _ _)
      _ = (g + 1) ^ Fintype.card τ := by simp
      _ ≤ 2 ^ (g + 2) ^ (g + 2) := house_pow_le_pow_house.trans Nat.lt_two_pow_self.le

private theorem solution_set_reduction_step (cut : main_sieve_estimate) {σ F : Type} [Fintype σ] [Field F]
    [CharZero F] {g N : ℕ} (hN : 2 ^ g * g ≤ N) (S : galois_descent_data_galois_descent_heights σ) (c : S.γ → F) (t : σ → F)
    (hS : S.size_bound_class g) (h_extra_29 : S.cone_small_valuation c t) (hex : bounded_algebraic_dependence g (S.trdeg_eq_via_adjoin_embedding c t)) :
    ∃ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), S'.size_bound_class N ∧ S'.cone_small_valuation c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
      (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card) := by
  classical
  obtain ⟨H, h_alg_indep_apply, h_second_component_18, h_coeff_degree_2⟩ := hex
  have h_g_le_n : g ≤ N := (Nat.le_mul_of_pos_left g (Nat.two_pow_pos g)).trans hN
  have hlen : ∀ k ≤ g, 2 ^ k * g ≤ N := fun k hk =>
    (Nat.mul_le_mul_right g (Nat.pow_le_pow_right two_pos hk)).trans hN
  have hK0 : rename Sum.swap H ≠ 0 := fun h =>
    h_alg_indep_apply (rename_injective _ Sum.swap_leftInverse.injective (h.trans (map_zero _).symm))
  have log_approx_bound : main_estimates_and_descent g (rename Sum.swap H) := height_rename_algebraic_independence_bounding _ h_second_component_18
  by_cases hc : (aeval (Sum.elim X (C ∘ fun j : S.U => c j)) (rename Sum.swap H) :
      MvPolynomial S.T F) = 0
  · obtain ⟨h, height_bound_with_discriminant_height_and_lattice_definitions, h_bounded_poly, h_diff_3⟩ := vanishing_descent_to_alpha _ _ hK0 log_approx_bound hc
    obtain ⟨ℓ, j, hℓ, he⟩ := cut S.γ ℤ F S.U S.H c h h_extra_29.1
      (fun h' => height_bound_with_discriminant_height_and_lattice_definitions (map_injective _ (algebraMap ℤ F).injective_int (h'.trans (map_zero _).symm)))
      h_diff_3
    refine ⟨
      { γ := S.γ
        U := S.U.erase j
        H := Function.update S.H j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) h))
        T := S.T
        R := S.R }, c, ⟨hS.1.trans h_g_le_n, fun i => ?_, fun i => poly_degree_monotone_algebraic_independence_bounding h_g_le_n (hS.2.2 i)⟩,
      ⟨he, h_extra_29.2⟩, fun j' => ⟨j', rfl⟩, Or.inr ⟨rfl, Finset.card_erase_lt_of_mem j.2⟩⟩
    dsimp only
    rcases eq_or_ne i j with rfl | hi
    · rw [Function.update_self]
      exact height_rename_algebraic_independence_bounding _
        (poly_degree_monotone_algebraic_independence_bounding (hlen _ (hℓ.trans h_bounded_poly.1)) (iterated_pderiv_bound_height_reduction_main_theorem h_bounded_poly id ℓ))
    · rw [Function.update_of_ne hi]
      exact poly_degree_monotone_algebraic_independence_bounding h_g_le_n (hS.2.1 i)
  · have hKc : (aeval (Sum.elim X (C ∘ c)) (rename (Sum.map id Subtype.val) (rename Sum.swap H)) :
        MvPolynomial S.T F) = aeval (Sum.elim X (C ∘ fun j : S.U => c j)) (rename Sum.swap H) := by
      rw [aeval_rename]
      congr 2
      funext x
      rcases x with x | x <;> rfl
    have h_bound_product : aeval (Sum.elim (fun i : S.T => t i) c)
        (rename (Sum.map id Subtype.val) (rename Sum.swap H)) = 0 := by
      rw [aeval_rename, aeval_rename]
      convert h_coeff_degree_2 using 3
      funext x
      rcases x with x | x <;> rfl
    obtain ⟨ℓ, j, hℓ, he⟩ := pderiv_elimination_step cut c S.T S.R t h_extra_29.2 _ (hKc ▸ hc) h_bound_product
    refine ⟨
      { γ := S.γ
        U := S.U
        H := S.H
        T := S.T.erase j
        R := Function.update S.R j (rename (Sum.elim (Sum.inr ∘ Subtype.val) Sum.inl)
          (ℓ.foldr (fun i Q => pderiv (Sum.inl i) Q)
            (rename (Sum.map id Subtype.val) (rename Sum.swap H)))) }, c,
      ⟨hS.1.trans h_g_le_n, fun i => poly_degree_monotone_algebraic_independence_bounding h_g_le_n (hS.2.1 i), fun i => ?_⟩, ⟨h_extra_29.1, he⟩,
      fun j' => ⟨j', rfl⟩, Or.inl (Finset.card_erase_lt_of_mem j.2)⟩
    dsimp only
    rcases eq_or_ne i j with rfl | hi
    · rw [Function.update_self]
      have total_coeff_degree : ℓ.length ≤ g := hℓ.trans ((aeval_substitution_total_degree_bound c _).trans
        ((totalDegree_rename_le _ _).trans log_approx_bound.1))
      exact height_rename_algebraic_independence_bounding _ (poly_degree_monotone_algebraic_independence_bounding (hlen _ total_coeff_degree)
        (iterated_pderiv_bound_height_reduction_main_theorem (height_rename_algebraic_independence_bounding _ log_approx_bound) Sum.inl ℓ))
    · rw [Function.update_of_ne hi]
      exact poly_degree_monotone_algebraic_independence_bounding h_g_le_n (hS.2.2 i)

private theorem number_field_solution_reduction (cut : main_sieve_estimate) {σ F : Type} [Fintype σ] [Field F]
    [NumberField F] {g N : ℕ} (hσ : Fintype.card σ ≤ g) (hN : 2 ^ g * (g + 2) ^ (g + 2) ≤ N)
    (S : galois_descent_data_galois_descent_heights σ) (c : S.γ → F) (t : σ → F) (hS : S.size_bound_class g) (h_extra_29 : S.cone_small_valuation c t) (r : ℝ)
    (hrel : height_bound_exists_diophantine_approximation_framework_2 g r fun i : S.T => t i) :
    ∃ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), S'.size_bound_class N ∧ S'.cone_small_valuation c' t ∧
      (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card := by
  classical
  obtain ⟨P, hP0, hPdeg, h_coeff_bound_9, hPz⟩ := hrel
  have hT : Fintype.card S.T ≤ g := (Fintype.card_coe S.T ▸ S.T.card_le_univ).trans hσ
  have house_pow_le_pow_house : (g + 2) ^ (g + 2) ≤ N := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos g)).trans hN
  have h_g_le_n : g ≤ N := ((Nat.le_self_pow (by omega) (g + 2)).trans' (by omega)).trans house_pow_le_pow_house
  have hQ := interpolation_via_aeval (γ := S.γ) c P hPdeg
  have hR : (fun i => (aeval (Sum.elim (fun j => C (Sum.elim c
      (fun e : S.T → Fin (g + 1) => P.coeff (finsupp_of_bounded_function_height_reduction_main_theorem e)) j)) X)
        (rename (Sum.map Sum.inl id) (S.R i)) : MvPolynomial σ F)) =
      fun i => aeval (Sum.elim (fun j => C (c j)) X) (S.R i) := funext fun i => by
    rw [aeval_rename]
    congr 2
    funext x
    rcases x with x | x <;> rfl
  obtain ⟨ℓ, j, hℓ, he⟩ := pderiv_elimination_step cut _ S.T
    (fun i => rename (Sum.map Sum.inl id) (S.R i)) t (by rw [hR]; exact h_extra_29.2)
    (interpolation_polynomial_height_reduction_main_theorem S.γ S.T g) (by rw [hQ]; exact hP0)
    (by rw [← aeval_aeval_compose_iterated_pderiv_height, hQ]; exact hPz)
  rw [hQ] at hℓ
  refine ⟨
    { γ := S.γ ⊕ (S.T → Fin (g + 1))
      U := S.U.disjSum Finset.univ
      H := Sum.elim (fun j => rename Sum.inl (S.H j)) 0
      T := S.T.erase j
      R := Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
        (rename (Sum.elim (Sum.inr ∘ Subtype.val) Sum.inl)
          (ℓ.foldr (fun i Q => pderiv (Sum.inl i) Q) (interpolation_polynomial_height_reduction_main_theorem S.γ S.T g))) },
    Sum.elim c fun e => P.coeff (finsupp_of_bounded_function_height_reduction_main_theorem e), ⟨?_, ?_, fun i => ?_⟩,
    ⟨disj_sum_solution_lift _ h_extra_29.1, he⟩, ?_, Finset.card_erase_lt_of_mem j.2⟩
  · change Fintype.card (S.γ ⊕ (S.T → Fin (g + 1))) ≤ N
    rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin]
    have hA : g < (g + 2) ^ g := g.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) g)
    have h₁ : (g + 1) ^ Fintype.card S.T ≤ (g + 2) ^ g :=
      (Nat.pow_le_pow_right (by omega) hT).trans (Nat.pow_le_pow_left (by omega) g)
    calc Fintype.card S.γ + (g + 1) ^ Fintype.card S.T ≤ (g + 2) ^ g * 4 := by
          have := hS.1
          omega
      _ ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (g + 2) ^ (g + 2) := (pow_add _ _ _).symm
      _ ≤ N := house_pow_le_pow_house
  · rintro (j | e)
    · exact poly_degree_monotone_algebraic_independence_bounding h_g_le_n (height_rename_algebraic_independence_bounding _ (hS.2.1 j))
    · exact ⟨by simp, by simp⟩
  · dsimp only
    rcases eq_or_ne i j with rfl | hi
    · rw [Function.update_self]
      exact height_rename_algebraic_independence_bounding _ (poly_degree_monotone_algebraic_independence_bounding
        ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (hℓ.trans hPdeg))).trans hN)
        (iterated_pderiv_bound_height_reduction_main_theorem (interpolation_polynomial_complexity_bound hT) Sum.inl ℓ))
    · rw [Function.update_of_ne hi]
      exact poly_degree_monotone_algebraic_independence_bounding h_g_le_n (height_rename_algebraic_independence_bounding _ (hS.2.2 i))
  · rintro (j | e)
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr (h_coeff_bound_9 _)

theorem main_prop_implication_result_height_reduction_main_theorem : prop_as_pderiv_to_main_implication := by
  intro cut G G' hG g σ F _ _ _ S c t hσ hS h_extra_29
  have hN := lift_succ_le hG g
  have hg : g ≤ (g + 2) ^ (g + 2) := (Nat.le_self_pow (by omega) (g + 2)).trans' (by omega)
  exact ⟨solution_set_reduction_step cut ((Nat.mul_le_mul_left _ hg).trans hN) S c t hS h_extra_29,
    fun r hrel => number_field_solution_reduction cut hσ hN S c t hS h_extra_29 r hrel⟩

end bounded_height_framework.V.algebraic_independence_bounding.dual_extension_main_theorem
