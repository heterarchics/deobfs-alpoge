import Proofs.jacobian_criterion_height

noncomputable section
namespace bounded_height_framework_2.field_jacobian_criterion_main
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

private def sum_nat_abs_coeffs_height_bounds_transfer {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem height_eq_sum_nat_abs_coeff {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    sum_nat_abs_coeffs_height_bounds_transfer P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

private theorem mvpoly_coeff_sum_triangle {σ : Type} (P Q : MvPolynomial σ ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (P + Q) ≤ sum_nat_abs_coeffs_height_bounds_transfer P + sum_nat_abs_coeffs_height_bounds_transfer Q := by
  classical
  rw [height_eq_sum_nat_abs_coeff (P + Q) _ support_add, height_eq_sum_nat_abs_coeff P (P.support ∪ Q.support)
    Finset.subset_union_left, height_eq_sum_nat_abs_coeff Q (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem l1_norm_sum_triangle_inequality {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_nat_abs_coeffs_height_bounds_transfer (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_nat_abs_coeffs_height_bounds_transfer (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_nat_abs_coeffs_height_bounds_transfer]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mvpoly_coeff_sum_triangle _ _).trans (Nat.add_le_add_left ih _)

private theorem norm_monomial {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, sum_nat_abs_coeffs_height_bounds_transfer]
  · simp [sum_nat_abs_coeffs_height_bounds_transfer, support_monomial, hc]

private theorem maxCoeffNatAbs_rename_le {σ τ : Type} (e : σ → τ) (P : MvPolynomial σ ℤ) :
    sum_nat_abs_coeffs_height_bounds_transfer (rename e P) ≤ sum_nat_abs_coeffs_height_bounds_transfer P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (l1_norm_sum_triangle_inequality _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, norm_monomial]

private theorem total_degree_pderiv_le {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_tsub (fun _ _ _ => Nat.zero_le _) |>.trans'
    (Finset.sum_le_sum fun j _ => by simp)

private theorem maxCoeffNatAbs_pderiv_le {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    sum_nat_abs_coeffs_height_bounds_transfer (pderiv i P) ≤ P.totalDegree * sum_nat_abs_coeffs_height_bounds_transfer P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (l1_norm_sum_triangle_inequality _ _).trans ?_
  rw [sum_nat_abs_coeffs_height_bounds_transfer, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, norm_monomial, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree P i))

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : b ≤ b') (hP : bounded_height_number_field_conditions b P) :
    bounded_height_number_field_conditions b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem height_rename_height_degree_bounds_2 {σ τ : Type} {b : ℕ} (e : σ → τ) {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_conditions b P) :
    bounded_height_number_field_conditions b (rename e P) :=
  ⟨(totalDegree_rename_le e P).trans h.1, (maxCoeffNatAbs_rename_le e P).trans h.2⟩

private theorem height_bound_partial_derivatives {σ : Type} {b D : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions b P)
    (hD : P.totalDegree ≤ D) (ℓ : List σ) :
    (ℓ.foldr (fun i Q => pderiv i Q) P).totalDegree ≤ D ∧
      bounded_height_number_field_conditions (b + ℓ.length * D) (ℓ.foldr (fun i Q => pderiv i Q) P) := by
  induction ℓ with
  | nil => exact ⟨hD, by simpa using hP⟩
  | cons i ℓ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [List.foldr_cons, List.length_cons]
    refine ⟨(total_degree_pderiv_le _ i).trans h1, (total_degree_pderiv_le _ i).trans (h2.trans ?_),
      (maxCoeffNatAbs_pderiv_le _ i).trans ?_⟩
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _
    · calc _ ≤ 2 ^ D * 2 ^ (b + ℓ.length * D) := Nat.mul_le_mul (h1.trans Nat.lt_two_pow_self.le) h3
        _ = 2 ^ (b + (ℓ.length + 1) * D) := by rw [← pow_add]; congr 1; ring

private def fin_to_finsupp_degree_vector {s g : ℕ} (E : Fin s → Fin (g + 1)) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (E i : ℕ)

private def auxiliary_polynomial_field_jacobian_criterion_main (γ : Type) {σ : Type} {s : ℕ} (e : Fin s → σ) (g : ℕ) :
    MvPolynomial ((γ ⊕ (Fin s → Fin (g + 1))) ⊕ σ) ℤ :=
  ∑ E, X (Sum.inl (Sum.inr E)) * rename (Sum.inr ∘ e) (monomial (fin_to_finsupp_degree_vector E) 1)

private theorem monomial_decomposition_of_bounded_polynomial {K : Type} [CommRing K] {s g : ℕ} (P : MvPolynomial (Fin s) K)
    (hP : P.totalDegree ≤ g) : ∑ E : Fin s → Fin (g + 1), monomial (fin_to_finsupp_degree_vector E) (P.coeff (fin_to_finsupp_degree_vector E)) = P := by
  classical
  have hinj : Function.Injective (fin_to_finsupp_degree_vector (s := s) (g := g)) := fun E E' h =>
    funext fun i => Fin.ext (by simpa [fin_to_finsupp_degree_vector] using DFunLike.congr_fun h i)
  rw [← Finset.sum_image (f := fun d => monomial d (P.coeff d)) fun E _ E' _ h => hinj h]
  conv_rhs => rw [P.as_sum]
  refine (Finset.sum_subset (fun d hd => ?_) fun d _ hd => ?_).symm
  · have hd' : ∀ i, d i < g + 1 := fun i =>
      Nat.lt_succ_of_le ((Finsupp.le_degree i d).trans ((le_totalDegree hd).trans hP))
    exact Finset.mem_image.2 ⟨fun i => ⟨d i, hd' i⟩, Finset.mem_univ _, by ext i; simp [fin_to_finsupp_degree_vector]⟩
  · simp [notMem_support_iff.1 hd]

private theorem subst_auxiliary_eq_rename {K γ σ : Type} [CommRing K] {s g : ℕ} (c : γ → K) (e : Fin s → σ)
    (P : MvPolynomial (Fin s) K) (hP : P.totalDegree ≤ g) :
    subst (Sum.elim c fun E => P.coeff (fin_to_finsupp_degree_vector E)) (auxiliary_polynomial_field_jacobian_criterion_main γ e g) = rename e P := by
  conv_rhs => rw [← monomial_decomposition_of_bounded_polynomial P hP]
  simp only [subst, auxiliary_polynomial_field_jacobian_criterion_main, map_sum, map_mul, aeval_X, aeval_rename, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun E _ => ?_
  simp [monomial_eq, Function.comp_def]

private theorem auxiliary_polynomial_degree_bound_field_jacobian_criterion_main {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    (auxiliary_polynomial_field_jacobian_criterion_main γ e g).totalDegree ≤ s * g + 1 := by
  refine totalDegree_finsetSum_le fun E _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X, add_comm]
  refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ?_)) 1
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i, id (fin_to_finsupp_degree_vector E i) ≤ ∑ _i : Fin s, g :=
        Finset.sum_le_sum fun i _ => by simpa [fin_to_finsupp_degree_vector] using Nat.lt_succ_iff.1 (E i).2
    _ = s * g := by simp

private theorem auxiliary_polynomial_height_bound_field_jacobian_criterion_main {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    bounded_height_number_field_conditions ((g + 1) ^ s + (s * g + 1)) (auxiliary_polynomial_field_jacobian_criterion_main γ e g) := by
  refine ⟨(auxiliary_polynomial_degree_bound_field_jacobian_criterion_main e).trans (Nat.le_add_left _ _), ?_⟩
  have h : sum_nat_abs_coeffs_height_bounds_transfer (auxiliary_polynomial_field_jacobian_criterion_main γ e g) ≤ (g + 1) ^ s :=
    calc _ ≤ ∑ k_param : Fin s → Fin (g + 1), 1 :=
          (l1_norm_sum_triangle_inequality _ _).trans (Finset.sum_le_sum fun E _ => by
            rw [rename_monomial, X, monomial_mul_monomial, one_mul, norm_monomial]; simp)
      _ = (g + 1) ^ s := by simp
  exact h.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))

private theorem subst_commutes_with_pderiv_field_jacobian_criterion_main {α β F : Type} [CommRing F] (c : α → F) (i : β) (P : MvPolynomial (α ⊕ β) ℤ) :
    subst c (pderiv (Sum.inr i) P) = pderiv i (subst c P) := by
  classical
  simp only [subst]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rcases v with a | b
    · simp [hp]
    · by_cases hb : b = i
      · subst hb; simp [hp]
      · simp [hp, hb]

private theorem subst_commutes_with_iterated_pderiv_field_jacobian_criterion_main {α β F : Type} [CommRing F] (c : α → F) (ℓ : List β)
    (P : MvPolynomial (α ⊕ β) ℤ) :
    subst c (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) P) = ℓ.foldr (fun i Q => pderiv i Q) (subst c P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons]; rw [subst_commutes_with_pderiv_field_jacobian_criterion_main, ih]

private theorem rename_commutes_with_iterated_pderiv_field_jacobian_criterion_main {α β R : Type} [CommRing R] {f : α → β} (hf : Function.Injective f)
    (ℓ : List α) (P : MvPolynomial α R) :
    rename f (ℓ.foldr (fun i Q => pderiv i Q) P) = (ℓ.map f).foldr (fun i Q => pderiv i Q) (rename f P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons, List.map_cons]; rw [← ih, pderiv_rename hf]

private theorem subst_rename_sum_inl_identity {γ δ ι F : Type} [CommRing F] (c : γ → F) (d : δ → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : subst (Sum.elim c d) (rename (Sum.map Sum.inl id) P) = subst c P := by
  simp only [subst, aeval_rename]
  congr 2
  funext k
  rcases k with k | k <;> rfl

private theorem good_seq_iterated_bound {g s d : ℕ} (hs : 1 ≤ s) (theorem_aux : s ≤ d) :
    g + (g + 1) ^ s ≤ (g + 2) ^ (d + 3) ∧ (g + 1) ^ s + (s * g + 1) * (g + 1) ≤ (g + 2) ^ (d + 3) := by
  set m := g + 2 with hm
  have exponential_inverse_for_level_two : 2 ≤ m := by omega
  have hM : m ^ (d + 3) = m ^ (d + 2) * m := pow_succ _ _
  have h1 : (g + 1) ^ s ≤ m ^ (d + 2) :=
    (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have eval_homogeneous_scaling_integral_nullstellensatz : s ≤ m ^ s := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left exponential_inverse_for_level_two s)
  have h2 : (s * g + 1) * (g + 1) ≤ m ^ (d + 2) :=
    calc (s * g + 1) * (g + 1) ≤ (s * m) * m := Nat.mul_le_mul (by nlinarith) (by omega)
      _ ≤ (m ^ s * m) * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ eval_homogeneous_scaling_integral_nullstellensatz)
      _ = m ^ (s + 2) := by ring
      _ ≤ m ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : g ≤ m ^ (d + 2) := (by omega : g ≤ m).trans (Nat.le_self_pow (by omega) m)
  have h4 : 2 * m ^ (d + 2) ≤ m ^ (d + 3) := by rw [hM, mul_comm]; exact Nat.mul_le_mul_left _ exponential_inverse_for_level_two
  constructor <;> omega

private theorem height_nonneg_valuation_evaluation_and_growth_bounds {k : Type} [Field k] [NumberField k] (x : k) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)

theorem main_implication_short_holds : main_implication_short := by
  intro cut k _ _ d g 𝓛 c a h hS h_intro_62 polynomial_evaluation_main_result
  classical
  obtain ⟨H, h_alg_indep_apply, h_property_2, polynomial_eval_result, h_coeff_degree_3⟩ := polynomial_evaluation_main_result
  set T := Finset.univ.map 𝓛.e with hT
  let toT : Fin 𝓛.s → T := fun i => ⟨𝓛.e i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
  have tot_injective : Function.Injective toT := fun i i' hii => 𝓛.e.injective (congrArg Subtype.val hii)
  obtain ⟨ℓ, j, hℓ, h_k_g_snd⟩ := cut (Fin d) k k T (fun i => subst c (𝓛.R i)) a (rename toT H) h_intro_62
    (by
      rw [Algebra.algebraMap_self, map_id]
      exact fun h' => h_alg_indep_apply (rename_injective _ tot_injective (by rw [h', map_zero])))
    (by rw [aeval_rename]; rw [← coe_aeval_eq_eval] at h_coeff_degree_3; exact h_coeff_degree_3)
  obtain ⟨j₀, -, sieve_bound⟩ := Finset.mem_map.1 j.2
  rw [← sieve_bound] at h_k_g_snd
  have hlen : ℓ.length ≤ g := hℓ.trans ((totalDegree_rename_le _ _).trans h_property_2)
  have hs1 : 1 ≤ 𝓛.s := Fin.pos j₀
  have theorem_aux : 𝓛.s ≤ d := by
    have := Fintype.card_le_of_embedding 𝓛.e
    rwa [Fintype.card_fin, Fintype.card_fin] at this
  obtain ⟨h_one_le_sz, h_iterated_bound_2⟩ := good_seq_iterated_bound (g := g) hs1 theorem_aux
  set J := (Finset.univ : Finset (Fin 𝓛.s)).erase j₀
  let index : Fin J.card → Fin 𝓛.s := fun m => (J.equivFin.symm m : Fin 𝓛.s)
  have h_third : Function.Injective index := fun m m' hm => J.equivFin.symm.injective (Subtype.ext hm)
  have kernel_nonzero : ∀ m, index m ≠ j₀ := fun m => (Finset.mem_erase.1 (J.equivFin.symm m).2).1
  have hcover : ∀ m, m ≠ j₀ → ∃ m', index m' = m := fun m hm =>
    ⟨J.equivFin ⟨m, Finset.mem_erase.2 ⟨hm, Finset.mem_univ m⟩⟩, by simp [index]⟩
  let c' : 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1)) → k := Sum.elim c fun E => H.coeff (fin_to_finsupp_degree_vector E)
  let D := (ℓ.map Subtype.val).foldr (fun i P => pderiv (Sum.inr i) P) (auxiliary_polynomial_field_jacobian_criterion_main 𝓛.γ 𝓛.e g)
  let witness_and_props : V.four_distinct_indices.system_data (Fin d) 0 :=
    { γ := 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))
      c := fun _ => 0
      s := J.card
      e := ⟨fun m => 𝓛.e (index m), 𝓛.e.injective.comp h_third⟩
      R := Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D
      ρ := fun i => i.elim0 }
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : Finset.univ.map witness_and_props.e = T.erase (𝓛.e j₀) := by
    ext y
    simp only [hT, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨fun h' => kernel_nonzero m (𝓛.e.injective h'), index m, rfl⟩
    · rintro ⟨hy, m, rfl⟩
      obtain ⟨m', hm'⟩ := hcover m fun h' => hy (h' ▸ rfl)
      exact ⟨m', show 𝓛.e (index m') = 𝓛.e m by rw [hm']⟩
  have hR : (fun i => subst c' (witness_and_props.R i)) = Function.update (fun i => subst c (𝓛.R i)) (𝓛.e j₀)
      (rename Subtype.val (List.foldr (fun i P => pderiv i P) (rename toT H) ℓ)) := by
    funext i
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D (𝓛.e j₀)) = _
      rw [Function.update_self, subst_commutes_with_iterated_pderiv_field_jacobian_criterion_main, subst_auxiliary_eq_rename c 𝓛.e H h_property_2,
        rename_commutes_with_iterated_pderiv_field_jacobian_criterion_main Subtype.val_injective, rename_rename]
      rfl
    · rw [Function.update_of_ne hi]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i) = _
      rw [Function.update_of_ne hi, subst_rename_sum_inl_identity]
  have h_jacobian_val_bounds : full_solution_conditions witness_and_props c' a := by
    show jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map witness_and_props.e) (fun i => subst c' (witness_and_props.R i)) a
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, hR]
    exact h_k_g_snd
  have h0 : 0 ≤ h := (height_nonneg_valuation_evaluation_and_growth_bounds _).trans (polynomial_eval_result 0)
  refine ⟨witness_and_props, c', ⟨?_, fun i => ?_, fun i => i.elim0⟩, h_jacobian_val_bounds, ?_, ?_⟩
  · show card (𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))) ≤ _
    rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.add_le_add_right hS.1 _).trans h_one_le_sz
  · show bounded_height_number_field_conditions _ (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i)
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      have hD := (height_bound_partial_derivatives (auxiliary_polynomial_height_bound_field_jacobian_criterion_main (γ := 𝓛.γ) (g := g) 𝓛.e)
        (auxiliary_polynomial_degree_bound_field_jacobian_criterion_main 𝓛.e) ((ℓ.map Subtype.val).map Sum.inr)).2
      rw [List.foldr_map] at hD
      refine poly_degree_monotone_algebraic_independence_bounding ?_ hD
      simp only [List.length_map]
      have : (𝓛.s * g + 1) + ℓ.length * (𝓛.s * g + 1) ≤ (𝓛.s * g + 1) * (g + 1) :=
        calc _ = (𝓛.s * g + 1) * (ℓ.length + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [Function.update_of_ne hi]
      exact poly_degree_monotone_algebraic_independence_bounding ((by omega : g ≤ g + (g + 1) ^ 𝓛.s).trans h_one_le_sz) (height_rename_height_degree_bounds_2 _ (hS.2.1 i))
  · show J.card + 1 = 𝓛.s
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    omega
  · rw [conductor_sum, conductor_sum, Fintype.sum_sum_type]
    simp only [c', Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ E : Fin 𝓛.s → Fin (g + 1), ht (H.coeff (fin_to_finsupp_degree_vector E)) ≤ ((g + 1 : ℝ)) ^ 𝓛.s * h := by
      refine (Finset.sum_le_sum fun E _ => polynomial_eval_result _).trans ?_
      simp
    have h2 : ((g + 1 : ℝ)) ^ 𝓛.s * h ≤ ((g : ℝ) + 1) ^ d * h :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) theorem_aux) h0
    linarith

end bounded_height_framework_2.field_jacobian_criterion_main
