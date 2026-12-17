module

public import Proofs.variable_height_reduction
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Core
open diophantine_approximation_height_bounds NumberField Height MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace core_height_reduction_holds

def sum_abs_coeffs_bounded_complexity_framework {τ : Type} (P : MvPolynomial τ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

lemma sum_abs_coeffs_over_superset_bounded_complexity_framework {τ : Type} (P : MvPolynomial τ ℤ) {s : Finset (τ →₀ ℕ)} (h : P.support ⊆ s) :
    sum_abs_coeffs_bounded_complexity_framework P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.1 ha]

lemma nat_abs_sum_add_le_number_field_approximation_and_witt_vectors {τ : Type} (P Q : MvPolynomial τ ℤ) : sum_abs_coeffs_bounded_complexity_framework (P + Q) ≤ sum_abs_coeffs_bounded_complexity_framework P + sum_abs_coeffs_bounded_complexity_framework Q := by
  classical
  rw [sum_abs_coeffs_over_superset_bounded_complexity_framework (P + Q) support_add, sum_abs_coeffs_over_superset_bounded_complexity_framework P Finset.subset_union_left,
    sum_abs_coeffs_over_superset_bounded_complexity_framework Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

lemma weight_sum_le_sum_weight_bounded_complexity_framework {τ ι : Type} (s : Finset ι) (f : ι → MvPolynomial τ ℤ) :
    sum_abs_coeffs_bounded_complexity_framework (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_abs_coeffs_bounded_complexity_framework (f i) :=
  Finset.le_sum_of_subadditive sum_abs_coeffs_bounded_complexity_framework (by simp [sum_abs_coeffs_bounded_complexity_framework]) nat_abs_sum_add_le_number_field_approximation_and_witt_vectors s f

lemma nat_abs_sum_monomial_bound {τ : Type} (s : τ →₀ ℕ) (a : ℤ) : sum_abs_coeffs_bounded_complexity_framework (monomial s a) ≤ a.natAbs := by
  classical
  unfold sum_abs_coeffs_bounded_complexity_framework
  rw [support_monomial]
  split_ifs with h <;> simp [h]

lemma poly_degree_monotone_algebraic_independence_bounding {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (hg : g ≤ g') (h : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

lemma rename_preserved {τ υ : Type} {g : ℕ} {P : MvPolynomial τ ℤ} {f : τ → υ} (hf : Function.Injective f)
    (h : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

lemma height_zero_polynomial_l1_norm_height {τ : Type} (g : ℕ) : bounded_height_number_field_structure g (0 : MvPolynomial τ ℤ) := ⟨by simp, by simp⟩

lemma finsum_mono_of_le {τ : Type} {e m : τ →₀ ℕ} (h : e ≤ m) : (e.sum fun _ x => x) ≤ m.sum fun _ x => x := by
  have := Finsupp.sum_add_index' (f := e) (g := m - e) (h := fun _ x => x) (fun _ => rfl) (fun _ _ _ => rfl)
  rw [add_tsub_cancel_of_le h] at this
  omega

def list_to_exponent_pair {τ : Type} : List τ → (τ →₀ ℕ) → (τ →₀ ℕ) × ℕ
  | [], d => (d, 1)
  | i :: ℓ, d => ((list_to_exponent_pair ℓ d).1 - Finsupp.single i 1, (list_to_exponent_pair ℓ d).2 * (list_to_exponent_pair ℓ d).1 i)

lemma foldr_pderiv_monomial {τ R : Type} [CommSemiring R] (ℓ : List τ) (d : τ →₀ ℕ) (a : R) :
    ℓ.foldr (fun i P => pderiv i P) (monomial d a) = monomial (list_to_exponent_pair ℓ d).1 (a * ((list_to_exponent_pair ℓ d).2 : R)) := by
  induction ℓ with
  | nil => simp [list_to_exponent_pair]
  | cons i ℓ ih => rw [List.foldr_cons, ih, pderiv_monomial]; simp [list_to_exponent_pair, mul_assoc]

lemma foldr_pderiv_exponent_leq_original {τ : Type} (ℓ : List τ) (d : τ →₀ ℕ) : (list_to_exponent_pair ℓ d).1 ≤ d := by
  induction ℓ with
  | nil => exact le_rfl
  | cons i ℓ ih => exact tsub_le_self.trans ih

lemma foldr_pderiv_coeff_bound {τ : Type} {g : ℕ} (ℓ : List τ) {d : τ →₀ ℕ} (hd : ∀ i, d i ≤ g) :
    (list_to_exponent_pair ℓ d).2 ≤ (g + 1) ^ ℓ.length := by
  induction ℓ with
  | nil => simp [list_to_exponent_pair]
  | cons i ℓ ih =>
    rw [List.length_cons, pow_succ]
    exact Nat.mul_le_mul ih ((foldr_pderiv_exponent_leq_original ℓ d i).trans ((hd i).trans (Nat.le_succ g)))

lemma foldr_pderiv_sum_distributes {τ ι R : Type} [CommSemiring R] (ℓ : List τ) (s : Finset ι) (f : ι → MvPolynomial τ R) :
    ℓ.foldr (fun i P => pderiv i P) (∑ m ∈ s, f m) = ∑ m ∈ s, ℓ.foldr (fun i P => pderiv i P) (f m) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons, ih, map_sum]

def lifted_iterated_derivative {σ F : Type} [Field F] (γ : Type) {T : Finset σ} (H₀ : MvPolynomial T F) (ℓ : List T) :
    MvPolynomial ((γ ⊕ H₀.support) ⊕ σ) ℤ :=
  ∑ m : H₀.support, X (Sum.inl (Sum.inr m)) *
    rename (Sum.inr ∘ Subtype.val) (monomial (list_to_exponent_pair ℓ m.1).1 ((list_to_exponent_pair ℓ m.1).2 : ℤ))

lemma lifted_iterated_derivative_eval {σ F γ : Type} [Field F] {T : Finset σ} (H₀ : MvPolynomial T F) (ℓ : List T) (c : γ → F) :
    aeval (Sum.elim (fun k => C (Sum.elim c (fun m : H₀.support => H₀.coeff m.1) k)) X) (lifted_iterated_derivative γ H₀ ℓ) =
      (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) H₀) : MvPolynomial σ F) := by
  conv_rhs => rw [as_sum H₀, foldr_pderiv_sum_distributes, map_sum, ← Finset.sum_coe_sort H₀.support]
  unfold lifted_iterated_derivative
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [foldr_pderiv_monomial, map_mul, aeval_X, aeval_rename]
  simp [monomial_eq, mul_assoc]

lemma bounded_poly_exponent_bound {σ F : Type} [Field F] {T : Finset σ} {H₀ : MvPolynomial T F} {m : T →₀ ℕ}
    (hm : m ∈ H₀.support) (i : T) : m i ≤ H₀.totalDegree := by
  refine le_trans ?_ (le_totalDegree hm)
  have := finsum_mono_of_le (Finsupp.single_le_iff.2 le_rfl : Finsupp.single i (m i) ≤ m)
  simpa [Finsupp.sum_single_index] using this

lemma mv_poly_support_card_bound_height_and_support_cardinality_bounds {σ F : Type} [Field F] {T : Finset σ} {H₀ : MvPolynomial T F} {g : ℕ}
    (total_coeff_degree : H₀.totalDegree ≤ g) (hT : T.card ≤ g) : H₀.support.card ≤ (g + 1) ^ g := by
  classical
  calc H₀.support.card ≤ (Fintype.piFinset fun _ : T => Finset.range (g + 1)).card :=
        Finset.card_le_card_of_injOn (fun d : T →₀ ℕ => (d : T → ℕ))
          (fun d hd => Fintype.mem_piFinset.2 fun i =>
            Finset.mem_range.2 (Nat.lt_succ_of_le ((bounded_poly_exponent_bound hd i).trans total_coeff_degree)))
          (fun d _ e _ h => DFunLike.coe_injective h)
    _ = (g + 1) ^ T.card := by simp [Fintype.card_piFinset]
    _ ≤ (g + 1) ^ g := Nat.pow_le_pow_right (Nat.succ_pos g) hT

lemma lifted_poly_degree_and_card_bound {σ F γ : Type} [Field F] {T : Finset σ} {H₀ : MvPolynomial T F} {g : ℕ} (ℓ : List T)
    (total_coeff_degree : H₀.totalDegree ≤ g) (hT : T.card ≤ g) (hℓ : ℓ.length ≤ g) :
    (lifted_iterated_derivative γ H₀ ℓ).totalDegree ≤ g + 1 ∧ sum_abs_coeffs_bounded_complexity_framework (lifted_iterated_derivative γ H₀ ℓ) ≤ (g + 1) ^ g * (g + 1) ^ g := by
  unfold lifted_iterated_derivative
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ?_)) 1
    exact (finsum_mono_of_le (foldr_pderiv_exponent_leq_original ℓ m.1)).trans ((le_totalDegree m.2).trans total_coeff_degree)
  · refine (weight_sum_le_sum_weight_bounded_complexity_framework _ _).trans ?_
    calc _ ≤ ∑ _m : H₀.support, (g + 1) ^ g := Finset.sum_le_sum fun m _ => by
          rw [rename_monomial, ← pow_one (X _), ← monomial_single_add]
          refine (nat_abs_sum_monomial_bound _ _).trans ?_
          rw [Int.natAbs_natCast]
          exact (foldr_pderiv_coeff_bound ℓ fun i => (bounded_poly_exponent_bound m.2 i).trans total_coeff_degree).trans
            (Nat.pow_le_pow_right (Nat.succ_pos g) hℓ)
      _ = H₀.support.card * (g + 1) ^ g := by simp
      _ ≤ (g + 1) ^ g * (g + 1) ^ g := Nat.mul_le_mul_right _ (mv_poly_support_card_bound_height_and_support_cardinality_bounds total_coeff_degree hT)

def update_structure_with_derivative {σ : Type} [DecidableEq σ] (S : galois_descent_data_galois_descent_heights σ) (M : Type) [Fintype M] (j : σ)
    (P : MvPolynomial ((S.γ ⊕ M) ⊕ σ) ℤ) : galois_descent_data_galois_descent_heights σ where
  γ := S.γ ⊕ M
  U := S.U.disjSum Finset.univ
  H := Sum.elim (fun k => rename Sum.inl (S.H k)) 0
  T := S.T.erase j
  R := Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j P

lemma update_preserves_property_coefficient_sums_and_derivative_lifts {σ F : Type} [Field F] [DecidableEq σ] (S : galois_descent_data_galois_descent_heights σ) (M : Type) [Fintype M] (j : σ)
    (P : MvPolynomial ((S.γ ⊕ M) ⊕ σ) ℤ) (c : S.γ → F) (b : M → F) (h : jacobian_nondegeneracy_algebraic_independence_bounding S.U S.H c) :
    jacobian_nondegeneracy_algebraic_independence_bounding (update_structure_with_derivative S M j P).U (update_structure_with_derivative S M j P).H (Sum.elim c b : (update_structure_with_derivative S M j P).γ → F) := by
  have hr : ∀ m : M, (Sum.inr m : S.γ ⊕ M) ∈ S.U.disjSum Finset.univ :=
    fun m => Finset.inr_mem_disjSum.2 (Finset.mem_univ m)
  refine ⟨fun i hi => ?_, fun v boolean_component_weight hsum => ?_⟩
  · cases i with
    | inl k =>
      have hk : k ∉ S.U := fun hk => hi (Finset.inl_mem_disjSum.2 hk)
      show aeval (Sum.elim c b) (rename Sum.inl (S.H k)) = 0
      rw [aeval_rename, Sum.elim_comp_inl]
      exact h.1 k hk
    | inr m => exact absurd (hr m) hi
  · have hw : (fun k => v (Sum.inl k)) = 0 := h.2 _ (fun l hl => boolean_component_weight _ (Finset.inl_mem_disjSum.2 hl)) fun k hk => by
      have : ∑ l : S.γ ⊕ M, v l * aeval (Sum.elim c b) (pderiv l (rename Sum.inl (S.H k))) = 0 :=
        hsum (Sum.inl k) fun hk' => hk (Finset.inl_mem_disjSum.1 hk')
      rw [Fintype.sum_sum_type] at this
      simpa [update_structure_with_derivative, pderiv_rename Sum.inl_injective, aeval_rename, boolean_component_weight _ (hr _)] using this
    funext l
    cases l with
    | inl k => exact congr_fun hw k
    | inr m => exact boolean_component_weight _ (hr m)

end core_height_reduction_holds

open core_height_reduction_holds in
theorem core_height_reduction_main_theorem : core_height_reduction_holds := by
  intro cut G G' hG g σ F _ _ _ S c t hσ hS h_extra_32 r ⟨H₀, h_mem_ideal, total_coeff_degree, h_approx_bound_12, house_zero_eq_zero_house_function_and_theta_polynomials⟩
  classical
  have hT : S.T.card ≤ g := (Finset.card_le_univ S.T).trans hσ
  obtain ⟨ℓ, j, hℓ, hE⟩ := cut σ F F S.T (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) t H₀ h_extra_32.2
    (by simpa [MvPolynomial.map_id] using h_mem_ideal) house_zero_eq_zero_house_function_and_theta_polynomials
  have h_coeff_degree_le : ℓ.length ≤ g := hℓ.trans total_coeff_degree
  obtain ⟨hq_exists, h_intro_37⟩ := lifted_poly_degree_and_card_bound (γ := S.γ) ℓ total_coeff_degree hT h_coeff_degree_le
  have h_thousand_le := hG.1
  have h₀ : g ≤ G^[2] g := h_thousand_le.le_iterate_self 2 g
  have h₁ : 1 ≤ G^[2] g := le_trans (by norm_num) (h_thousand_le.thousand_le_double_iterate g)
  have hs : g + 1 ≤ G^[3] g := h_thousand_le.c_plus_8_le_C h₀ h₁
  have hp : (g + 1) ^ g ≤ G^[4] g := h_thousand_le.two_pow_q_le_C hs (h_thousand_le.up h₀ (by norm_num))
  have hq : (g + 1) ^ g * (g + 1) ^ g ≤ G' g := hG.le (h_thousand_le.entropy_subadditive hp hp) (by norm_num)
  have hc : g + (g + 1) ^ g ≤ G' g := hG.le (h_thousand_le.c_plus_8_le_C (h_thousand_le.up h₀ (by norm_num)) hp) (by norm_num)
  have hd : g + 1 ≤ G' g := hG.le hs (by norm_num)
  have hg : g ≤ G' g := hG.le h₀ (by norm_num)
  have hQ : bounded_height_number_field_structure (G' g) (lifted_iterated_derivative S.γ H₀ ℓ) :=
    ⟨hq_exists.trans hd, h_intro_37.trans (hq.trans (Nat.lt_two_pow_self).le)⟩
  refine ⟨update_structure_with_derivative S H₀.support j (lifted_iterated_derivative S.γ H₀ ℓ), Sum.elim c fun m => H₀.coeff m.1, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    ?_, Finset.card_erase_lt_of_mem j.2⟩
  · show Fintype.card (S.γ ⊕ H₀.support) ≤ G' g
    rw [Fintype.card_sum, Fintype.card_coe]
    exact le_trans (Nat.add_le_add hS.1 (mv_poly_support_card_bound_height_and_support_cardinality_bounds total_coeff_degree hT)) hc
  · intro k
    cases k with
    | inl k => exact poly_degree_monotone_algebraic_independence_bounding hg (rename_preserved Sum.inl_injective (hS.2.1 k))
    | inr m => exact height_zero_polynomial_l1_norm_height _
  · intro i
    by_cases hi : i = j
    · subst hi
      simpa [update_structure_with_derivative] using hQ
    · simpa [update_structure_with_derivative, Function.update_of_ne hi] using
        poly_degree_monotone_algebraic_independence_bounding hg (rename_preserved (Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩) (hS.2.2 i))
  · exact update_preserves_property_coefficient_sums_and_derivative_lifts S H₀.support j _ c _ h_extra_32.1
  · have key : (fun i => aeval (Sum.elim (fun k => C ((Sum.elim c fun m : H₀.support => H₀.coeff m.1) k)) X)
          ((update_structure_with_derivative S H₀.support j (lifted_iterated_derivative S.γ H₀ ℓ)).R i) : σ → MvPolynomial σ F) =
        Function.update (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) (↑j)
          (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) H₀)) := by
      funext i
      by_cases hi : i = j
      · subst hi
        simpa [update_structure_with_derivative] using lifted_iterated_derivative_eval H₀ ℓ c
      · simp only [update_structure_with_derivative, Function.update_of_ne hi, aeval_rename]
        congr 2
        funext x
        cases x <;> rfl
    rw [← key] at hE
    exact hE
  · intro k
    cases k with
    | inl k => exact Or.inl ⟨k, rfl⟩
    | inr m => exact Or.inr (h_approx_bound_12 m.1)

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Core
