module
public import Proofs.valuation_height_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
namespace special_inverse_set
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem height_rename_injective_number_field_approximation_and_witt_vectors {g : ℕ} {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (h : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using h.2

private theorem degree_of_variable {g : ℕ} {σ : Type} (i : σ) (hg : 1 ≤ g) : bounded_height_number_field_structure g (X i : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X]; exact hg, by rw [support_X]; simp [Nat.one_le_two_pow]⟩

private theorem constant_one_genericity {g : ℕ} {σ : Type} : bounded_height_number_field_structure g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp [Nat.one_le_two_pow]⟩

private theorem g_bounded_monotone {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem grow_gt_id {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by omega : b < b + 2) ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem le_iterate_self {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) : ∀ n b, n + b ≤ G^[n] b
  | 0, b => by simp
  | n + 1, b => by
    rw [Function.iterate_succ_apply]
    have := le_iterate_self hG n (G b)
    have := grow_gt_id hG b
    omega

private theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {n m : ℕ} (h : n ≤ m) (b : ℕ) : G^[n] b ≤ G^[m] b :=
  Function.monotone_iterate_of_id_le (fun x => (grow_gt_id hG x).le) h b

private theorem iterate_bound_under_domination {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') {n : ℕ} (hn : n ≤ 99) (b : ℕ) :
    G^[n] b ≤ G' b := by
  have h := left_kernel_of_one_minus_eps.2 b
  rw [Function.iterate_one] at h
  refine le_trans (iterate_monotone_teichmuller_lift_construction_3 left_kernel_of_one_minus_eps.1 ?_ b) h
  have := le_iterate_self left_kernel_of_one_minus_eps.1 99 b
  omega

private theorem aeval_composition_sum_elim_iterated_approximation_valuations {γ k K : Type} [Field k] [Field K] [Algebra k K] {c : γ → k} {r : ℕ}
    (x : Fin (r + 1) → K) (q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ) :
    aeval x (aeval (Sum.elim (fun j => C (c j)) X) q) = aeval (Sum.elim (fun j => algebraMap k K (c j)) x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

variable {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.good_basis_structure_derivation_height_main o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem evaluation_divisibility_monotone {τ R : Type} [CommRing R] {y : τ → R} {x : R} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, g_bounded_monotone h hb, he⟩

def phi_to_algebraic_indep_data (hΦ : Φ.setup_satisfies_conditions g c U T) : alg_indep_data_algebraic_independence_bounding where
  K := K
  τ := U ⊕ T
  y := vars_avoiding_subgroup c U ξ T
  indep := hΦ.2.2.2.2.1

theorem constants_algebraically_independent (hΦ : Φ.setup_satisfies_conditions g c U T) (j : γ) :
    bounded_dependence_with_constant g (vars_avoiding_subgroup c U ξ T) (algebraMap k K (c j)) := by
  obtain ⟨H, h0, hb, he⟩ := hΦ.2.2.2.2.2.1 j
  have hf : Function.Injective (Option.map (Sum.inl : U → U ⊕ T)) := Option.map_injective Sum.inl_injective
  refine ⟨rename (Option.map Sum.inl) H, fun h => h0 (rename_injective _ hf (by simpa using h)),
    height_rename_injective_number_field_approximation_and_witt_vectors hf hb, ?_⟩
  have hc : (fun o : Option (U ⊕ T) => o.elim (algebraMap k K (c j)) (vars_avoiding_subgroup c U ξ T)) ∘ Option.map Sum.inl =
      algebraMap k K ∘ fun o : Option U => o.elim (c j) fun j : U => c j := by
    funext o; cases o <;> rfl
  rw [aeval_rename, hc, aeval_algebraMap_apply, he, map_zero]

theorem ratio_algebraically_independent {G : ℕ → ℕ} (hT : hypotheses G) (hΦ : Φ.setup_satisfies_conditions g c U T) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (l : Fin (r + 1)) : bounded_dependence_with_constant (G g) (vars_avoiding_subgroup c U ξ T) (ξ l / ξ b) := by
  have hg : 1 ≤ g := by have := hΦ.2.1; omega
  have hq : bounded_rational_expression g ξ (ξ l / ξ b) :=
    ⟨X l, X b, degree_of_variable l hg, degree_of_variable b hg, by rw [aeval_X]; exact hb, by rw [aeval_X, aeval_X, mul_div_cancel₀ _ hb]⟩
  exact (hT.1.2.1 (phi_to_algebraic_indep_data hΦ) g (Fin (r + 1))).1 ξ (ξ l / ξ b) (fun l => (hΦ.2.2.2.2.2.2 l).1) hq

theorem degree_bound_aeval_2 {G : ℕ → ℕ} (hT : hypotheses G) (hG : good_function_structure_probabilistic_independence_bounds G) (hΦ : Φ.setup_satisfies_conditions g c U T) {b : Fin (r + 1)}
    (hb : ξ b ≠ 0) {p : MvPolynomial (Fin (r + 1)) k} (hp : integer_lift_property g c p) :
    bounded_dependence_with_constant (G (G g)) (vars_avoiding_subgroup c U ξ T) (aeval (fun l => ξ l / ξ b) p) := by
  obtain ⟨q, hq, rfl⟩ := hp
  have hle : g ≤ G g := (grow_gt_id hG g).le
  rw [aeval_composition_sum_elim_iterated_approximation_valuations]
  set w : γ ⊕ Fin (r + 1) → K := Sum.elim (fun j => algebraMap k K (c j)) fun l => ξ l / ξ b
  have hw : bounded_rational_expression (G g) w (aeval w q) :=
    ⟨q, 1, g_bounded_monotone hle hq, constant_one_genericity, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul]⟩
  refine (hT.1.2.1 (phi_to_algebraic_indep_data hΦ) (G g) (γ ⊕ Fin (r + 1))).1 w _ ?_ hw
  rintro (j | l)
  · exact evaluation_divisibility_monotone hle (constants_algebraically_independent hΦ j)
  · exact ratio_algebraically_independent hT hΦ hb l

theorem double_iterate_bound {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') (g : ℕ) : G (G g) ≤ G' g :=
  iterate_bound_under_domination left_kernel_of_one_minus_eps (n := 2) (by omega) g

theorem lift_iterate_monotone {G G' G'' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') (hJ' : level_relation 1 G' G'') (g : ℕ) :
    G'^[9] g ≤ G'' g ∧ G (G'^[9] g) ≤ G'' g := by
  refine ⟨iterate_bound_under_domination hJ' (by omega) g, le_trans ?_ (iterate_bound_under_domination hJ' (n := 10) (by omega) g)⟩
  rw [Function.iterate_succ_apply']
  exact (iterate_bound_under_domination left_kernel_of_one_minus_eps (n := 1) (by omega) _)

end special_inverse_set
end valuation_height_bounds_3.derivation_height_main
