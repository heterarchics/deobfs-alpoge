import Proofs.valuation_transcendence
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.congruence_degree_decomposition.homogeneous_prime_annihilator
open MvPolynomial
open Fintype (card)
open scoped Polynomial
variable {k σ τ ι ν R S : Type} [Field k] [CommRing R] [CommRing S]

variable (k) in
structure step_function_structure_entropy_decomposition_determinant [Algebra k R] (B : ℕ → R → Prop) : Prop where
  mono : ∀ {a b x}, a ≤ b → B a x → B b x
  add : ∀ {a x y}, B a x → B a y → B a (x + y)
  mul : ∀ {a b x y}, B a x → B b y → B (a + b) (x * y)
  const_nat_is_pred : ∀ c : k, B 0 (algebraMap k R c)

section
variable [Algebra k R] {B : ℕ → R → Prop} (h : step_function_structure_entropy_decomposition_determinant k B) {g : σ → R} (hg : ∀ i, B 1 (g i))
include h hg
theorem step_function_structure_entropy_decomposition_determinant.prod_2 (e : σ → ℕ) (s : Finset σ) : B (∑ i ∈ s, e i) (∏ i ∈ s, g i ^ e i) := by
  classical
  have o : B 0 1 := map_one (algebraMap k R) ▸ h.const_nat_is_pred 1
  have p : ∀ i n, B n (g i ^ n) := fun i n => by
    induction n with
    | zero => rwa [pow_zero]
    | succ n ih => exact pow_succ (g i) n ▸ h.mul ih (hg i)
  induction s using Finset.induction_on with
  | empty => exact o
  | insert i s n ih =>
    rw [Finset.prod_insert n, Finset.sum_insert n]
    exact h.mul (p i _) ih
theorem step_function_structure_entropy_decomposition_determinant.eval_analytic_at {N : MvPolynomial σ k} {d : ℕ} (l : N.totalDegree ≤ d) : B d (aeval g N) := by
  rw [aeval_def, eval₂_eq]
  exact Finset.sum_induction _ (B d) (fun _ _ => h.add) (h.mono d.zero_le (map_zero (algebraMap k R) ▸ h.const_nat_is_pred 0)) fun β m =>
    h.mono ((zero_add _).trans_le ((le_totalDegree m).trans l)) (h.mul (h.const_nat_is_pred _) (h.prod_2 hg β β.support))
end

theorem totalDegree_is_bounded_degree_family : step_function_structure_entropy_decomposition_determinant k fun d (A : MvPolynomial σ k) => A.totalDegree ≤ d :=
  ⟨fun a b => b.trans a, fun a b => (totalDegree_add _ _).trans (max_le a b), fun a b => (totalDegree_mul _ _).trans (add_le_add a b),
    fun c => (totalDegree_C c).le⟩

theorem constant_map_preserves_degree_bound (c : MvPolynomial ι k) {d : ℕ} (h : c.totalDegree ≤ d) : (C c : MvPolynomial τ _).totalDegree ≤ d ∧
    ∀ α, ((C c : MvPolynomial τ _).coeff α).totalDegree ≤ d := by
  classical
  refine ⟨(totalDegree_C _).trans_le d.zero_le, fun α => ?_⟩
  rw [coeff_C]
  split_ifs
  exacts [h, d.zero_le]

theorem iterated_coeff_degree_bound_is_bounded_family : step_function_structure_entropy_decomposition_determinant k fun d (Q : MvPolynomial τ (MvPolynomial ι k)) => Q.totalDegree ≤ d ∧ ∀ α, (Q.coeff α).totalDegree ≤ d := by
  classical
  refine ⟨fun a b => ⟨b.1.trans a, fun α => (b.2 α).trans a⟩, fun a b => ⟨(totalDegree_add _ _).trans (max_le a.1 b.1), fun α => ?_⟩,
    fun a b => ⟨(totalDegree_mul _ _).trans (add_le_add a.1 b.1), fun α => ?_⟩, fun c => constant_map_preserves_degree_bound _ (totalDegree_C c).le⟩
  · simpa using totalDegree_is_bounded_degree_family.add (a.2 α) (b.2 α)
  · rw [coeff_mul]
    exact totalDegree_finsetSum_le fun x _ => totalDegree_is_bounded_degree_family.mul (a.2 _) (b.2 _)

theorem variable_in_iterated_poly_has_degree_one (i : τ) : (X i : MvPolynomial τ (MvPolynomial ι k)).totalDegree ≤ 1 ∧
    ∀ α, ((X i : MvPolynomial τ (MvPolynomial ι k)).coeff α).totalDegree ≤ 1 := by
  classical
  refine ⟨(totalDegree_X i).le, fun α => ?_⟩
  rw [X, coeff_monomial]
  split_ifs <;> simp

theorem box (σ : Type) [Fintype σ] (d : ℕ) : ∃ F : Finset (σ →₀ ℕ), F.card ≤ (d + 1) ^ card σ ∧ ∀ β, β ∈ F ↔ ∑ i ∈ β.support, β i ≤ d := by
  classical
  refine ⟨((Fintype.piFinset fun _ => Finset.range (d + 1)).image Finsupp.equivFunOnFinite.symm).filter fun β => ∑ i ∈ β.support, β i ≤ d,
    (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp)), fun β => Finset.mem_filter.trans (and_iff_right_of_imp fun h =>
      Finset.mem_image.2 ⟨β, Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ((Finsupp.le_degree i β).trans h)), by simp⟩)⟩

def aux_mvpoly_construction (F : Finset (σ →₀ ℕ)) (g : F → R) : MvPolynomial σ R := ∑ β, monomial β.1 (g β)
def upper_tail_sup (F : Finset (σ →₀ ℕ)) (g : F → R) (z : σ → R) : R := ∑ β, g β * ∏ i ∈ β.1.support, z i ^ β.1 i

variable {F : Finset (σ →₀ ℕ)}
theorem aux_poly_aeval_evaluation (f : R →+* S) (g : F → R) (z : σ → S) : eval₂ f z (aux_mvpoly_construction F g) = upper_tail_sup F (fun β => f (g β)) z := by
  simp only [aux_mvpoly_construction, upper_tail_sup, eval₂_sum, eval₂_monomial, Finsupp.prod]
theorem ring_hom_commutes_with_finset_eval (f : R →+* S) (g : F → R) (z : σ → R) : f (upper_tail_sup F g z) = upper_tail_sup F (fun β => f (g β)) fun i => f (z i) := by
  simp only [upper_tail_sup, map_sum, map_mul, map_prod, map_pow]
theorem coeff_in_ring_if_nonzero (g : F → R) (β : F) : (aux_mvpoly_construction F g).coeff β = g β := by
  classical
  simp [aux_mvpoly_construction, coeff_monomial]
theorem coeff_of_finset_monomial_sum_outside (g : F → R) {β : σ →₀ ℕ} (h : β ∉ F) : (aux_mvpoly_construction F g).coeff β = 0 := by
  classical
  rw [aux_mvpoly_construction, coeff_sum]
  exact Finset.sum_eq_zero fun γ _ => by rw [coeff_monomial, if_neg fun e : γ.1 = β => h (e ▸ γ.2)]
theorem reconstruct_from_coefficients_bounded_degree_family_monomials {P : MvPolynomial σ R} (h : P.support ⊆ F) : (aux_mvpoly_construction F fun β => P.coeff β) = P := MvPolynomial.ext _ _ fun β => by
  by_cases m : β ∈ F
  · exact coeff_in_ring_if_nonzero _ ⟨β, m⟩
  · rw [coeff_of_finset_monomial_sum_outside _ m, notMem_support_iff.1 fun u => m (h u)]
theorem totalDegree_of_finset_monomial_sum (g : F → R) {d : ℕ} (h : ∀ β ∈ F, ∑ i ∈ β.support, β i ≤ d) : (aux_mvpoly_construction F g).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun β _ => (totalDegree_monomial_le _ _).trans (h _ β.2)
theorem total_degree_bound_of_substitution {g : F → MvPolynomial ν k} {z : σ → MvPolynomial ν k} {a d : ℕ} (hg : ∀ β, (g β).totalDegree ≤ a) (hz : ∀ i, (z i).totalDegree ≤ 1)
    (h : ∀ β ∈ F, ∑ i ∈ β.support, β i ≤ d) : (upper_tail_sup F g z).totalDegree ≤ a + d :=
  totalDegree_finsetSum_le fun β _ => totalDegree_is_bounded_degree_family.mul (hg β) ((totalDegree_is_bounded_degree_family.prod_2 hz _ _).trans (h _ β.2))

theorem mv_mv_eval_injective [Infinite k] {P Q : MvPolynomial τ (MvPolynomial ι k)} (h : ∀ a z, eval₂ (eval z) a P = eval₂ (eval z) a Q) : P = Q :=
  MvPolynomial.ext _ _ fun α => MvPolynomial.funext fun z => by
    rw [← coeff_map, ← coeff_map, MvPolynomial.funext (p := map (eval z) P) (q := map (eval z) Q) fun a => by rw [eval_map, eval_map, h]]

theorem pair_eval_alg_hom (a : τ → k) (z : ι → k) (g : σ → MvPolynomial τ (MvPolynomial ι k)) (N : MvPolynomial σ k) :
    eval₂ (eval z) a (aeval g N) = eval (fun i => eval₂ (eval z) a (g i)) N := by
  induction N using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.algebraMap_apply]
  | add p q u v => simp only [map_add, eval₂_add, u, v]
  | mul_X p i u => simp only [map_mul, eval₂_mul, u, aeval_X, eval_X]

theorem approx_eq_base_case (p q : ι → k) (s : k) (f : MvPolynomial ι k) :
    (aeval (fun i => Polynomial.C (p i) + Polynomial.C (q i) * Polynomial.X) f).eval s = eval₂ (RingHom.id k) (fun i => p i + q i * s) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q u v => simp only [map_add, Polynomial.eval_add, eval₂_add, u, v]
  | mul_X p i u => simp [u]

theorem step_indicator_diff_orthogonal_pair_lattice_steps {V I : Type} [Fintype ν] [Fintype V] {B : ℕ} (hB : card (ν ⊕ V) ≤ B) (E : I → MvPolynomial (ν ⊕ V) k) (hE : ∀ i, (E i).totalDegree ≤ B) :
    ∃ M ≤ B, ∃ (T : Set (MvPolynomial (Fin M) k)) (e : ν ↪ Fin M), (∀ A ∈ T, A.totalDegree ≤ B) ∧
      (· ∘ e) '' {x | ∀ A ∈ T, eval x A = 0} = {t | ∃ w : V → k, ∀ i, eval (Sum.elim t w) (E i) = 0} := by
  have ε := Fintype.equivFin (ν ⊕ V)
  refine ⟨_, hB, Set.range fun i => rename ε (E i), Function.Embedding.inl.trans ε.toEmbedding,
    Set.forall_mem_range.2 fun i => (totalDegree_rename_le _ _).trans (hE i), Set.ext fun t => ⟨?_, ?_⟩⟩
  · rintro ⟨x, h, rfl⟩
    refine ⟨x ∘ ε ∘ Sum.inr, fun i => ?_⟩
    have := h _ ⟨i, rfl⟩
    rw [eval_rename, ← Sum.elim_comp_inl_inr (x ∘ ε)] at this
    exact this
  · rintro ⟨w, h⟩
    refine ⟨Sum.elim t w ∘ ε.symm, Set.forall_mem_range.2 fun i => ?_, funext fun i => by simp⟩
    rw [eval_rename, Function.comp_assoc, ε.symm_comp_self]
    exact h i

theorem leaf_2 [Infinite k] {A : Type} {s G : Finset A} (sub : s ⊆ G) {r : A → k[X]} (off : ∀ α, α ∉ s → r α = 0) {δ : ℕ} (hr : ∀ α, (r α).natDegree ≤ δ) :
    (∃ B : A → k[X], (∃ α, (r α).coeff δ ≠ 0) ∧ (∀ α, (B α).natDegree ≤ δ) ∧ ∑ α ∈ s, B α * r α = 1) ↔
      ∃ (B : G → Fin (δ + 1) → k) (w : G → k) (ρ : Fin δ → k), (∀ x, ∑ α, w α * (r α).eval x = x ^ δ + ∑ j, ρ j * x ^ j.1) ∧
        ∀ x, ∑ α, (∑ j, B α j * x ^ j.1) * (r α).eval x = 1 := by
  classical
  have e : ∀ B : A → k[X], ∑ α ∈ s, B α * r α = ∑ α : G, B α * r α := fun B =>
    (Finset.sum_subset sub fun α _ n => by rw [off α n, mul_zero]).trans (Finset.sum_coe_sort G fun α => B α * r α).symm
  constructor
  · rintro ⟨B, ⟨α, n⟩, b, o⟩
    have m : α ∈ G := sub (by_contra fun u => n (by simp [off α u]))
    refine ⟨fun α j => (B α).coeff j, Pi.single ⟨α, m⟩ ((r α).coeff δ)⁻¹, fun j => ((r α).coeff δ)⁻¹ * (r α).coeff j, fun x => ?_, fun x => ?_⟩
    · simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hr α)), Finset.sum_range_succ, mul_add, inv_mul_cancel_left₀ n, add_comm,
        Finset.sum_range, Finset.mul_sum]
      simp only [mul_assoc]
    · have := congrArg (Polynomial.eval x) ((e B).symm.trans o)
      rw [Polynomial.eval_finset_sum, Polynomial.eval_one] at this
      refine Eq.trans (Finset.sum_congr rfl fun β _ => ?_) this
      rw [Polynomial.eval_mul, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (b β)), Finset.sum_range]
  · rintro ⟨B, w, ρ, a, b⟩
    refine ⟨fun α => if h : α ∈ G then ∑ j, Polynomial.C (B ⟨α, h⟩ j) * Polynomial.X ^ j.1 else 0, not_forall.1 fun z => ?_, fun α => ?_,
      (e _).trans (Polynomial.funext fun x => ?_)⟩
    · have u : ∑ α : G, Polynomial.C (w α) * r α = Polynomial.X ^ δ + ∑ j, Polynomial.C (ρ j) * Polynomial.X ^ j.1 :=
        Polynomial.funext fun x => by simpa [Polynomial.eval_finset_sum] using a x
      have v := congrArg (Polynomial.coeff · δ) u
      simp only [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.degree_sum_fin_lt ρ)] at v
      simp [z] at v
    · dsimp only
      split_ifs
      · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ j.2)
      · simp
    · simpa [Polynomial.eval_finset_sum] using b x

theorem variable_elimination_with_bezout [Fintype ν] [Fintype ι] (N : MvPolynomial (τ ⊕ ι ⊕ ν) k) (F F' : Finset (ι →₀ ℕ)) (G : Finset (τ →₀ ℕ)) {n δ B : ℕ} (hN : N.totalDegree ≤ n)
    (hF : ∀ β ∈ F, ∑ i ∈ β.support, β i ≤ n) (hF' : ∀ β ∈ F', ∑ i ∈ β.support, β i ≤ n) (hG : ∀ β ∈ G, ∑ i ∈ β.support, β i ≤ n) (box_power : 3 * n + 2 ≤ B)
    (box_scalar_multiple : card ν + (F.card + F.card + (card ι + card ι + (G.card * F'.card + G.card * (δ + 1) + (G.card + δ)))) ≤ B) :
    ∃ M ≤ B, ∃ (T : Set (MvPolynomial (Fin M) k)) (e : ν ↪ Fin M), (∀ A ∈ T, A.totalDegree ≤ B) ∧
      (· ∘ e) '' {x | ∀ A ∈ T, eval x A = 0} = {t | ∃ (c u : F → k) (P : G → F' → k) (p q : ι → k) (A : G → Fin (δ + 1) → k) (w : G → k) (ρ : Fin δ → k),
        (∀ a z, eval (Sum.elim a (Sum.elim z t)) N = upper_tail_sup F c z * upper_tail_sup G (fun α => upper_tail_sup F' (P α) z) a) ∧ ∑ β, u β * c β = 1 ∧
        (∀ s, ∑ α, w α * upper_tail_sup F' (P α) (fun i => p i + q i * s) = s ^ δ + ∑ j, ρ j * s ^ j.1) ∧
          ∀ s, ∑ α, (∑ j, A α j * s ^ j.1) * upper_tail_sup F' (P α) (fun i => p i + q i * s) = 1} := by
  let V := (F ⊕ F) ⊕ (ι ⊕ ι) ⊕ (G × F' ⊕ G × Fin (δ + 1)) ⊕ G ⊕ Fin δ
  let y : V → MvPolynomial (ν ⊕ V) k := fun v => X (.inr v)
  let r : k → G → MvPolynomial (ν ⊕ V) k := fun s α => upper_tail_sup F' (fun β => y (.inr (.inr (.inl (.inl (α, β))))))
    fun i => y (.inr (.inl (.inl i))) + y (.inr (.inl (.inr i))) * C s
  have parameter_y_at_least_one : ∀ v, (y v).totalDegree ≤ 1 := fun v => (totalDegree_X _).le
  have c0 : ∀ (c : k) d, (C c : MvPolynomial (ν ⊕ V) k).totalDegree ≤ d := fun c d => (totalDegree_C c).trans_le d.zero_le
  have r1 : ∀ s α, (r s α).totalDegree ≤ 1 + n := fun s α => total_degree_bound_of_substitution (fun _ => parameter_y_at_least_one _) (fun i => totalDegree_is_bounded_degree_family.add (parameter_y_at_least_one _) (totalDegree_is_bounded_degree_family.mul (parameter_y_at_least_one _) (c0 s 0))) hF'
  have pointwise_subset_of_family_eq : ∀ {x z : MvPolynomial (ν ⊕ V) k}, x.totalDegree ≤ B → z.totalDegree ≤ B → (x - z).totalDegree ≤ B := fun a b =>
    (totalDegree_sub _ _).trans (max_le a b)
  obtain ⟨M, l, T, e, h1, h2⟩ := step_indicator_diff_orthogonal_pair_lattice_steps (k := k) (V := V) (B := B) (by simpa [V] using box_scalar_multiple) (Sum.elim
    (fun x : (τ → k) × (ι → k) => aeval (Sum.elim (fun i => C (x.1 i)) (Sum.elim (fun i => C (x.2 i)) fun i => X (.inl i))) N -
      upper_tail_sup F (fun β => y (.inl (.inl β))) (fun i => C (x.2 i)) *
        upper_tail_sup G (fun α => upper_tail_sup F' (fun β => y (.inr (.inr (.inl (.inl (α, β)))))) fun i => C (x.2 i)) fun i => C (x.1 i))
    (Sum.elim (fun _ : Unit => ∑ β, y (.inl (.inr β)) * y (.inl (.inl β)) - C 1) (Sum.elim
      (fun s : k => ∑ α, y (.inr (.inr (.inr (.inl α)))) * r s α - (C (s ^ δ) + ∑ j, y (.inr (.inr (.inr (.inr j)))) * C (s ^ j.1)))
      fun s : k => ∑ α, (∑ j, y (.inr (.inr (.inl (.inr (α, j))))) * C (s ^ j.1)) * r s α - C 1))) (by
    rintro (x | _ | s | s)
    · exact pointwise_subset_of_family_eq (totalDegree_is_bounded_degree_family.eval_analytic_at (by rintro (i | i | i); exacts [c0 _ 1, c0 _ 1, (totalDegree_X _).le]) (by omega))
        ((totalDegree_is_bounded_degree_family.mul (total_degree_bound_of_substitution (fun _ => parameter_y_at_least_one _) (fun _ => c0 _ 1) hF) (total_degree_bound_of_substitution (fun _ => total_degree_bound_of_substitution (fun _ => parameter_y_at_least_one _) (fun _ => c0 _ 1) hF') (fun _ => c0 _ 1) hG)).trans
          (by omega))
    · exact pointwise_subset_of_family_eq (totalDegree_finsetSum_le fun _ _ => (totalDegree_is_bounded_degree_family.mul (parameter_y_at_least_one _) (parameter_y_at_least_one _)).trans (by omega)) (c0 _ _)
    · exact pointwise_subset_of_family_eq (totalDegree_finsetSum_le fun _ _ => (totalDegree_is_bounded_degree_family.mul (parameter_y_at_least_one _) (r1 _ _)).trans (by omega))
        (totalDegree_is_bounded_degree_family.add (c0 _ _) (totalDegree_finsetSum_le fun _ _ => (totalDegree_is_bounded_degree_family.mul (parameter_y_at_least_one _) (c0 _ 0)).trans (by omega)))
    · exact pointwise_subset_of_family_eq (totalDegree_finsetSum_le fun _ _ => (totalDegree_is_bounded_degree_family.mul (totalDegree_finsetSum_le fun _ _ => totalDegree_is_bounded_degree_family.mul (parameter_y_at_least_one _) (c0 _ 0)) (r1 _ _)).trans (by omega))
        (c0 _ _))
  refine ⟨M, l, T, e, h1, h2.trans (Set.ext fun t => ?_)⟩
  have u : ∀ (w : V → k) (a : τ → k) (z : ι → k), eval (Sum.elim t w) (aeval (Sum.elim (fun i => C (a i)) (Sum.elim (fun i => C (z i)) fun i => X (.inl i))) N) =
      eval (Sum.elim a (Sum.elim z t)) N := fun w a z => (comp_aeval_apply _ (aeval (Sum.elim t w)) N).trans
    (congrArg (aeval · N) (funext (by rintro (i | i | i) <;> simp)))
  simp only [Set.mem_setOf_eq, Sum.forall, Prod.forall, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, map_add, map_sum, ring_hom_commutes_with_finset_eval, u, r, y, eval_X, eval_C,
    sub_eq_zero, forall_const]
  exact ⟨fun ⟨w, h⟩ => ⟨_, _, _, _, _, _, _, _, h⟩, fun ⟨c, u, P, p, q, A, w, ρ, h⟩ => ⟨Sum.elim (Sum.elim c u) (Sum.elim (Sum.elim p q)
    (Sum.elim (Sum.elim (Function.uncurry P) (Function.uncurry A)) (Sum.elim w ρ))), h⟩⟩

theorem le_of_le_default {n a b f f' g δ Y : ℕ} (h : n + 1 ≤ Y) (ha : a ≤ n) (hb : b ≤ n) (hf : f ≤ Y) (hf' : f' ≤ Y) (hg : g ≤ Y) (hδ : δ ≤ n) :
    3 * n + 2 ≤ 9 * (Y * Y) ∧ a + (f + f + (b + b + (g * f' + g * (δ + 1) + (g + δ)))) ≤ 9 * (Y * Y) := by
  have := Nat.le_mul_self Y
  have := Nat.mul_le_mul hg hf'
  have := Nat.mul_le_mul hg (show δ + 1 ≤ Y by omega)
  omega

end transcendence_main_conjectures.congruence_degree_decomposition.homogeneous_prime_annihilator

namespace transcendence_main_conjectures.congruence_degree_decomposition
open MvPolynomial homogeneous_prime_annihilator
open Fintype (card)

theorem from_2 (lin : transcendence_main_conjectures.matrix_extension_degree_bound) (pair_eliminate : derivation_frame_existence.primcodable_structure.closure_under_arithmetic) : transcendence_main_conjectures.self_product_condition := by
  have c1 : Computable fun n : ℕ => (n + 1) ^ (n + 1) := ((pair_eliminate (· + 1) (· + 1)).2 Computable.succ Computable.succ).2.2.1
  refine ⟨fun n => 9 * ((n + 1) ^ (n + 1) * (n + 1) ^ (n + 1)), ((pair_eliminate (fun _ => 9) _).2 (Computable.const 9) ((pair_eliminate _ _).2 c1 c1).2.1).2.1,
    fun n k _ _ _ τ ι ν _ _ _ N hc hN δ => ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (n + 1) ^ (n + 1) := ⟨_, rfl⟩
  simp only [← hY]
  have residual_vector : n + 1 ≤ Y := hY ▸ Nat.le_self_pow n.succ_ne_zero _
  have parameter_y_at_least_one : ∀ d e, d ≤ n → e ≤ n → (d + 1) ^ e ≤ Y := fun d e a b =>
    hY ▸ (Nat.pow_le_pow_left (Nat.succ_le_succ a) e).trans (Nat.pow_le_pow_right n.succ_pos (b.trans n.le_succ))
  have mollified_bound : ∀ t, (pointwise_subset_of_family_eq t N).totalDegree ≤ n ∧ ∀ α, ((pointwise_subset_of_family_eq t N).coeff α).totalDegree ≤ n := fun t => iterated_coeff_degree_bound_is_bounded_family.eval_analytic_at (by
    rintro (i | i | i)
    exacts [variable_in_iterated_poly_has_degree_one i, constant_map_preserves_degree_bound _ (totalDegree_X i).le, constant_map_preserves_degree_bound _ ((totalDegree_C _).trans_le zero_le_one)]) hN
  have ev : ∀ t a z, eval₂ (eval z) a (pointwise_subset_of_family_eq t N) = eval (Sum.elim a (Sum.elim z t)) N := fun t a z => (pair_eval_alg_hom a z _ N).trans
    (congrArg (eval · N) (funext (by rintro (i | i | i) <;> simp)))
  have dg : ∀ t (c : MvPolynomial ι k) P, c ≠ 0 → pointwise_subset_of_family_eq t N = C c * P → ∀ α ∈ P.support,
      ∑ i ∈ α.support, α i ≤ n ∧ c.totalDegree + (P.coeff α).totalDegree ≤ n := fun t c P c0 e α m => by
    have u : (pointwise_subset_of_family_eq t N).coeff α = c * P.coeff α := by rw [e, coeff_C_mul]
    refine ⟨(le_totalDegree (mem_support_iff.2 (u.trans_ne (mul_ne_zero c0 (mem_support_iff.1 m))))).trans (mollified_bound t).1, ?_⟩
    rw [← totalDegree_mul_of_isDomain c0 (mem_support_iff.1 m), ← u]
    exact (mollified_bound t).2 α
  by_cases hδ : δ ≤ n
  swap
  · obtain ⟨M, l, T, e, h1, h2⟩ := step_indicator_diff_orthogonal_pair_lattice_steps (k := k) (ν := ν) (V := Empty) (B := 9 * (Y * Y)) (by
      have := Nat.le_mul_self Y
      simp only [Fintype.card_sum, Fintype.card_eq_zero]
      omega) (fun _ : Unit => 1) fun _ => by simp
    refine ⟨M, l, _, e, ⟨T, h1, rfl⟩, h2.trans (Set.ext fun t => ⟨fun ⟨w, h⟩ => absurd (h ()) (by simp), fun ⟨c, c0, P, p, u⟩ => absurd ?_ hδ⟩)⟩
    exact p.2 ▸ Finset.sup_le fun α m => (Nat.le_add_left _ _).trans (dg t c P c0 u α m).2
  obtain ⟨F, f1, f2⟩ := box ι n
  obtain ⟨F', q_factor, h_witness_31⟩ := box ι δ
  obtain ⟨G, g1, g2⟩ := box τ n
  obtain ⟨box_power, box_scalar_multiple⟩ := le_of_le_default residual_vector (a := card ν) (b := card ι) (by omega) (by omega) (f1.trans (parameter_y_at_least_one _ _ le_rfl (by omega)))
    (q_factor.trans (parameter_y_at_least_one _ _ hδ (by omega))) (g1.trans (parameter_y_at_least_one _ _ le_rfl (by omega))) hδ
  obtain ⟨M, l, T, e, h1, h2⟩ := variable_elimination_with_bezout N F F' G hN (fun β => (f2 β).1) (fun β m => ((h_witness_31 β).1 m).trans hδ) (fun β => (g2 β).1) box_power box_scalar_multiple
  refine ⟨M, l, _, e, ⟨T, h1, rfl⟩, h2.trans (Set.ext fun t => ?_)⟩
  have e1 : ∀ (c : F → k) (P : G → F' → k), pointwise_subset_of_family_eq t N = C (aux_mvpoly_construction F c) * aux_mvpoly_construction G (fun α => aux_mvpoly_construction F' (P α)) ↔
      ∀ a z, eval (Sum.elim a (Sum.elim z t)) N = upper_tail_sup F c z * upper_tail_sup G (fun α => upper_tail_sup F' (P α) z) a := fun c P => by
    have u : ∀ a z, eval₂ (eval z) a (C (aux_mvpoly_construction F c) * aux_mvpoly_construction G fun α => aux_mvpoly_construction F' (P α)) = upper_tail_sup F c z * upper_tail_sup G (fun α => upper_tail_sup F' (P α) z) a := fun a z => by
      rw [eval₂_mul, eval₂_C, aux_poly_aeval_evaluation]
      exact congrArg₂ (· * upper_tail_sup G · a) (aux_poly_aeval_evaluation (RingHom.id k) c z) (funext fun α => aux_poly_aeval_evaluation (RingHom.id k) (P α) z)
    exact ⟨fun h a z => by rw [← ev, h, u], fun h => mv_mv_eval_injective fun a z => by rw [ev, h, u]⟩
  have e2 : ∀ P : G → F' → k, condition_P δ (aux_mvpoly_construction G fun α => aux_mvpoly_construction F' (P α)) ↔ ∃ (p q : ι → k) (A : G → Fin (δ + 1) → k) (w : G → k) (ρ : Fin δ → k),
      (∀ s, ∑ α, w α * upper_tail_sup F' (P α) (fun i => p i + q i * s) = s ^ δ + ∑ j, ρ j * s ^ j.1) ∧
        ∀ s, ∑ α, (∑ j, A α j * s ^ j.1) * upper_tail_sup F' (P α) (fun i => p i + q i * s) = 1 := fun P => by
    have d : ∀ α, ((aux_mvpoly_construction G fun α => aux_mvpoly_construction F' (P α)).coeff α).totalDegree ≤ δ := fun α => by
      by_cases m : α ∈ G
      · exact (congrArg totalDegree (coeff_in_ring_if_nonzero _ ⟨α, m⟩)).trans_le (totalDegree_of_finset_monomial_sum _ fun β => (h_witness_31 β).1)
      · simp [coeff_of_finset_monomial_sum_outside _ m]
    refine (lin k ι τ δ _).trans ((and_iff_right d).trans (exists₂_congr fun p q => (leaf_2 (G := G)
      (fun α m => by_contra fun u => mem_support_iff.1 m (coeff_of_finset_monomial_sum_outside _ u)) (fun α m => by rw [notMem_support_iff.1 m, map_zero]) fun α =>
        (aeval_natDegree_le _ (d α) _ (n := 1) fun i => by
          rw [add_comm]
          exact Polynomial.natDegree_linear_le).trans_eq (mul_one δ)).trans ?_))
    simp only [approx_eq_base_case, coeff_in_ring_if_nonzero, aux_poly_aeval_evaluation, RingHom.id_apply]
  constructor
  · rintro ⟨c, u, P, p, q, A, w, ρ, a, b, h⟩
    refine ⟨aux_mvpoly_construction F c, fun z => one_ne_zero (b.symm.trans (Finset.sum_eq_zero fun β _ => ?_)), _, (e2 P).2 ⟨p, q, A, w, ρ, h⟩, (e1 c P).2 a⟩
    rw [← coeff_in_ring_if_nonzero c β, z]
    simp
  · rintro ⟨c, c0, P, pr, u⟩
    have P0 : P ≠ 0 := fun z => not_isUnit_zero (pr.1 0 fun α => by simp [z])
    obtain ⟨α, m⟩ := support_nonempty.2 P0
    have s1 : c.support ⊆ F := fun β b => (f2 β).2 ((le_totalDegree b).trans ((Nat.le_add_right _ _).trans (dg t c P c0 u α m).2))
    have s2 : (aux_mvpoly_construction G fun α => aux_mvpoly_construction F' fun β => (P.coeff α).coeff β) = P :=
      (congrArg (aux_mvpoly_construction G) (funext fun α => reconstruct_from_coefficients_bounded_degree_family_monomials fun β b => (h_witness_31 β).2 ((le_totalDegree b).trans (((lin k ι τ δ P).1 pr).1 α)))).trans
        (reconstruct_from_coefficients_bounded_degree_family_monomials fun α m => (g2 α).2 (dg t c P c0 u α m).1)
    obtain ⟨β, b⟩ := support_nonempty.2 c0
    obtain ⟨p, q, A, w, ρ, h⟩ := (e2 fun α β => (P.coeff α).coeff β).1 (s2.symm ▸ pr)
    classical
    refine ⟨fun β => c.coeff β, Pi.single ⟨β, s1 b⟩ (c.coeff β)⁻¹, _, p, q, A, w, ρ, (e1 _ _).1 (by rw [s2, reconstruct_from_coefficients_bounded_degree_family_monomials s1, u]), ?_, h⟩
    simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact inv_mul_cancel₀ (mem_support_iff.1 b)

end transcendence_main_conjectures.congruence_degree_decomposition
