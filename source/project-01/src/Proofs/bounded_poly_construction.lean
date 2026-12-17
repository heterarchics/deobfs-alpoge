import Proofs.lattice_height_reduction
import Proofs.iterated_partial_derivatives

noncomputable section
namespace bounded_height_framework_2.additive_point_functor
open bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller
open MvPolynomial NumberField diophantine_approximation_height_bounds Height bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.primcodable_structure.iterated_pderiv_height
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open Fintype (card)
open bounded_height_framework_2.field_jacobian_criterion_main (tale_point_data tangent_direction_condition conductor_sum)
variable {F : Type} [Field F]

private def fin_to_finsupp_degree_vector {s g : ℕ} (E : Fin s → Fin (g + 1)) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (E i : ℕ)

private def generic_polynomial_construction (γ : Type) {σ : Type} {s : ℕ} (e : Fin s → σ) (g : ℕ) :
    MvPolynomial ((γ ⊕ (Fin s → Fin (g + 1))) ⊕ σ) ℤ :=
  ∑ E, X (Sum.inl (Sum.inr E)) * rename (Sum.inr ∘ e) (monomial (fin_to_finsupp_degree_vector E) 1)

private theorem monomial_decomposition_of_bounded_polynomial {s g : ℕ} (P : MvPolynomial (Fin s) F) (hP : P.totalDegree ≤ g) :
    ∑ E : Fin s → Fin (g + 1), monomial (fin_to_finsupp_degree_vector E) (P.coeff (fin_to_finsupp_degree_vector E)) = P := by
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

private theorem subst_rename_coefficient_identity {γ σ : Type} {s g : ℕ} (c : γ → F) (e : Fin s → σ)
    (P : MvPolynomial (Fin s) F) (hP : P.totalDegree ≤ g) :
    subst (Sum.elim c fun E => P.coeff (fin_to_finsupp_degree_vector E)) (generic_polynomial_construction γ e g) = rename e P := by
  conv_rhs => rw [← monomial_decomposition_of_bounded_polynomial P hP]
  simp only [subst, generic_polynomial_construction, map_sum, map_mul, aeval_X, aeval_rename, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun E _ => ?_
  simp [monomial_eq, Function.comp_def]

private theorem rename_commutes_with_iterated_pderiv_height_bound_conjectures_and_lattice_reduction {α β R : Type} [CommRing R] {f : α → β} (hf : Function.Injective f)
    (ℓ : List α) (P : MvPolynomial α R) :
    rename f (iterated_pderiv_list ℓ P) = iterated_pderiv_list (ℓ.map f) (rename f P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => rw [iterated_pderiv_cons, List.map_cons, iterated_pderiv_cons, ← ih, pderiv_rename hf]

private theorem totalDegree_bound_of_constructed_poly {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    (generic_polynomial_construction γ e g).totalDegree ≤ s * g + 1 := by
  refine totalDegree_finsetSum_le fun E _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X, add_comm]
  refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ?_)) 1
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i, id (fin_to_finsupp_degree_vector E i) ≤ ∑ _i : Fin s, g :=
        Finset.sum_le_sum fun i _ => by simpa [fin_to_finsupp_degree_vector] using Nat.lt_succ_iff.1 (E i).2
    _ = s * g := by simp

private theorem card_support_bound_of_constructed_poly {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    sum_nat_abs_coeffs_height_bounds_transfer (generic_polynomial_construction γ e g) ≤ (g + 1) ^ s := by
  calc _ ≤ ∑ k_param : Fin s → Fin (g + 1), 1 :=
        (l1_norm_sum_triangle_inequality _ _).trans (Finset.sum_le_sum fun E _ => by
          rw [rename_monomial, X, monomial_mul_monomial, one_mul, height_monomial_one])
    _ = (g + 1) ^ s := by simp

private theorem le_G_prime {a : ℕ} {G G' : ℕ → ℕ} (hG : matrix_reduction_relation a G G') (g : ℕ) : tower_growth_function_number_field_approximation_and_witt_vectors a g ≤ G' g := by
  have homogeneous_component_id : ∀ b, b ≤ G b := fun b =>
    ((by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)).trans (hG.1.2 b)
  have is_match_at : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih => exact fun b => by rw [Function.iterate_succ_apply]; exact (homogeneous_component_id b).trans (ih _)
  calc tower_growth_function_number_field_approximation_and_witt_vectors a g ≤ G g := hG.1.2 g
    _ ≤ G^[8] (G g) := is_match_at 8 _
    _ = G^[9] g := (Function.iterate_succ_apply G 8 g).symm
    _ ≤ G' g := hG.2 g

private theorem lower_bound_height_bound_conjectures_and_lattice_reduction {a g s : ℕ} (hs : s ≤ a) :
    g + (g + 1) ^ s + (s * g + 1) * (g + 1) ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g := by
  show _ ≤ (a + g + 2) ^ (a + 10) ^ 2
  set m := a + g + 2 with hm
  have h1 : (g + 1) ^ s ≤ m ^ (a + 3) :=
    ((Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) hs)).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (s * g + 1) * (g + 1) ≤ m ^ 3 := by
    have h : s * g + 1 ≤ m * m := by nlinarith
    calc (s * g + 1) * (g + 1) ≤ (m * m) * m := Nat.mul_le_mul h (by omega)
      _ = m ^ 3 := by ring
  have h3 : m ^ 3 ≤ m ^ (a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : g ≤ m ^ (a + 3) := (by omega : g ≤ m).trans (Nat.le_self_pow (by omega) m)
  calc _ ≤ 4 * m ^ (a + 3) := by omega
    _ ≤ m ^ 2 * m ^ (a + 3) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = m ^ (a + 5) := by ring
    _ ≤ m ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)

private theorem height_nonneg_valuation_evaluation_and_growth_bounds [NumberField F] (q : F) : 0 ≤ ht q :=
  div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)

private theorem eval_rename_sum_inl_identity {γ δ ι S : Type} [CommRing S] (c : γ → S) (d : δ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : ring_hom_from_pq (Sum.elim c d) x (rename (Sum.map Sum.inl id) P) = ring_hom_from_pq c x P := by
  simp only [ring_hom_from_pq, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext k
  rcases k with k | k <;> rfl

private theorem subst_rename_sum_inl_identity {γ δ ι F : Type} [CommRing F] (c : γ → F) (d : δ → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : subst (Sum.elim c d) (rename (Sum.map Sum.inl id) P) = subst c P := by
  simp only [subst, aeval_rename]
  congr 2
  funext k
  rcases k with k | k <;> rfl

private theorem pderiv_commutes_rename_sum_inl {γ δ ι : Type} (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv (Sum.inr l) (rename (Sum.map (Sum.inl : γ → γ ⊕ δ) id) P) =
      rename (Sum.map Sum.inl id) (pderiv (Sum.inr l) P) :=
  pderiv_rename (Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩) (Sum.inr l) P

private theorem aeval_pderiv_R {γ σ : Type} (c : γ → F) (t : σ → F) (l : σ) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (pderiv l (subst c P)) = ring_hom_from_pq c t (pderiv (Sum.inr l) P) := by
  show aeval t (pderiv l (aeval (Sum.elim (fun j => C (c j)) X) P)) = _
  rw [← aeval_commutes_with_pderiv_algebraic_independence_bounding, aeval_aeval_compose_iterated_pderiv_height, aeval_def, algebraMap_int_eq]
  rfl

private theorem sum_linear_combination_distributes {ι κ : Type} [Fintype ι] (w : ι → F) (u v : κ → F) (t : F) (f : ι → κ) :
    ∑ l, w l * (u - t • v) (f l) = ∑ l, w l * u (f l) - t * ∑ l, w l * v (f l) := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem transfer_matrix_factorization {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 witness_and_props : system_data σ r}
    {c₀ : 𝓛.γ → F} {c' : witness_and_props.γ → F}
    {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    (h_extra_37 : tale_point_data 𝓛 c₀ x V A) (j₀ : Fin 𝓛.s) (index : Fin witness_and_props.s → Fin 𝓛.s) (h_third : Function.Injective index)
    (kernel_nonzero : ∀ k, index k ≠ j₀) (he : ∀ k, witness_and_props.e k = 𝓛.e (index k)) (hcover : ∀ k, k ≠ j₀ → ∃ k', index k' = k)
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i, ring_hom_from_pq c' x (witness_and_props.ρ i) = ring_hom_from_pq c₀ x (𝓛.ρ i))
    (diophantine_last : (fun i => subst c' (witness_and_props.ρ i)) = fun i => subst c₀ (𝓛.ρ i))
    (htan : ∀ v, tangent_direction_condition witness_and_props c' x v ↔ tangent_direction_condition 𝓛 c₀ x v)
    (h_jacobian_val_bounds : jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map witness_and_props.e) (fun i => subst c' (witness_and_props.R i)) (x ∘ Sum.inl))
    (height_bound_bilinear : ∀ i, i ≠ 𝓛.e j₀ → ∀ l, ring_hom_from_pq c' (x ∘ Sum.inl) (pderiv (Sum.inr l) (witness_and_props.R i)) =
      ring_hom_from_pq c₀ (x ∘ Sum.inl) (pderiv (Sum.inr l) (𝓛.R i))) :
    ∃ A', tale_point_data witness_and_props c' x V A' := by
  classical
  set L : (σ ⊕ Fin r → F) → F := fun v =>
    ∑ l, ring_hom_from_pq c' (x ∘ Sum.inl) (pderiv (Sum.inr l) (witness_and_props.R (𝓛.e j₀))) * v (Sum.inl l)
  have hout : ∀ i, i ∉ Finset.univ.map witness_and_props.e → i ≠ 𝓛.e j₀ → i ∉ Finset.univ.map 𝓛.e := by
    intro i hi hij hi'
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hi'
    obtain ⟨k', rfl⟩ := hcover k fun h => hij (h ▸ rfl)
    exact hi (Finset.mem_map.2 ⟨k', Finset.mem_univ _, he k'⟩)
  have hL : L (A j₀) ≠ 0 := by
    intro h0
    have ratio_le_sum_cross := h_jacobian_val_bounds.2 (fun l => A j₀ (Sum.inl l)) (fun l hl => ?_) (fun i hi => ?_)
    · have h1 := congrFun ratio_le_sum_cross (𝓛.e j₀)
      simp [h_extra_37.rational_independence_exponentiation] at h1
    · obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hl
      rw [he, h_extra_37.rational_independence_exponentiation]
      simp [Ne.symm (kernel_nonzero k)]
    · simp only [aeval_pderiv_R]
      by_cases hij : i = 𝓛.e j₀
      · subst hij
        rw [← h0]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      · simp only [height_bound_bilinear i hij]
        rw [← (h_extra_37.shift_le_x j₀).2 i (hout i hi hij)]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨fun k => A (index k) - (L (A (index k)) / L (A j₀)) • A j₀,
    ⟨h_extra_37.ne_zero, fun i => (house_zero_eq_zero_house_function_and_theta_polynomials i).trans (h_extra_37.zero i), by rw [diophantine_last]; exact h_extra_37.h_det_ne_zero_14, h_jacobian_val_bounds,
      h_extra_37.dual, fun i => (htan _).2 (h_extra_37.tangent i), fun i k => ?_, fun k => ⟨(htan _).2 fun i => ?_, fun i hi => ?_⟩⟩⟩
  · simp [he, h_extra_37.rational_independence_exponentiation, h_third.eq_iff, (kernel_nonzero k).symm]
  · have h := sum_linear_combination_distributes (fun l => ring_hom_from_pq c₀ x (pderiv (Sum.inr l) (𝓛.ρ i))) (A (index k)) (A j₀)
      (L (A (index k)) / L (A j₀)) id
    simp only [id] at h
    rw [h, (h_extra_37.shift_le_x _).1 i, (h_extra_37.shift_le_x j₀).1 i, mul_zero, sub_zero]
  · by_cases hij : i = 𝓛.e j₀
    · subst hij
      rw [sum_linear_combination_distributes]
      change L (A (index k)) - L (A (index k)) / L (A j₀) * L (A j₀) = 0
      rw [div_mul_cancel₀ _ hL, sub_self]
    · simp only [height_bound_bilinear i hij]
      rw [sum_linear_combination_distributes, (h_extra_37.shift_le_x _).2 i (hout i hi hij), (h_extra_37.shift_le_x j₀).2 i (hout i hi hij),
        mul_zero, sub_zero]

theorem main_result_universal_implication : prop_universal_simple_implication := by
  intro cut a G G' hG F _ _ σ _ _ r g 𝓛 c₀ x V A h hσ hS h_extra_37 hrel
  classical
  obtain ⟨H, h_alg_indep_apply, h_property_2, polynomial_eval_result, h_coeff_degree_3⟩ := hrel
  have hN := le_G_prime hG g
  have hsa : 𝓛.s ≤ a := by
    have := Fintype.card_le_of_embedding 𝓛.e
    rw [Fintype.card_fin] at this
    exact this.trans hσ
  have log_height_upper_bound_height_bounds_and_monotonicity := lower_bound_height_bound_conjectures_and_lattice_reduction (g := g) hsa
  have h0 : 0 ≤ h := (height_nonneg_valuation_evaluation_and_growth_bounds _).trans (polynomial_eval_result 0)
  let toT : Fin 𝓛.s → Finset.univ.map 𝓛.e := fun i => ⟨𝓛.e i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
  have tot_injective : Function.Injective toT := fun i i' hii => 𝓛.e.injective (congrArg Subtype.val hii)
  obtain ⟨ℓ, j, hℓ, h_k_g_snd⟩ := cut σ F F (Finset.univ.map 𝓛.e) (fun i => subst c₀ (𝓛.R i)) (x ∘ Sum.inl)
    (rename toT H) h_extra_37.etale
    (by
      rw [Algebra.algebraMap_self, map_id]
      exact fun h' => h_alg_indep_apply (rename_injective _ tot_injective (by rw [h', map_zero])))
    (by rw [aeval_rename]; exact h_coeff_degree_3)
  obtain ⟨j₀, -, sieve_bound⟩ := Finset.mem_map.1 j.2
  rw [← sieve_bound] at h_k_g_snd
  have hlen : ℓ.length ≤ g := hℓ.trans ((totalDegree_rename_le _ _).trans h_property_2)
  set J := (Finset.univ : Finset (Fin 𝓛.s)).erase j₀
  let index : Fin J.card → Fin 𝓛.s := fun k => (J.equivFin.symm k : Fin 𝓛.s)
  have h_third : Function.Injective index := fun k k' hk => J.equivFin.symm.injective (Subtype.ext hk)
  have kernel_nonzero : ∀ k, index k ≠ j₀ := fun k => (Finset.mem_erase.1 (J.equivFin.symm k).2).1
  have hcover : ∀ k, k ≠ j₀ → ∃ k', index k' = k := fun k hk =>
    ⟨J.equivFin ⟨k, Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩⟩, by simp [index]⟩
  let c' : 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1)) → F := Sum.elim c₀ fun E => H.coeff (fin_to_finsupp_degree_vector E)
  let D := iterated_pderiv_list ((ℓ.map Subtype.val).map Sum.inr) (generic_polynomial_construction 𝓛.γ 𝓛.e g)
  let witness_and_props : system_data σ r :=
    { γ := 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))
      c := 0
      s := J.card
      e := ⟨fun k => 𝓛.e (index k), 𝓛.e.injective.comp h_third⟩
      R := Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D
      ρ := fun i => rename (Sum.map Sum.inl id) (𝓛.ρ i) }
  let c₁ : witness_and_props.γ → F := c'
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : Finset.univ.map witness_and_props.e = (Finset.univ.map 𝓛.e).erase (𝓛.e j₀) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨fun h' => kernel_nonzero k (𝓛.e.injective h'), index k, rfl⟩
    · rintro ⟨hy, k, rfl⟩
      obtain ⟨k', hk'⟩ := hcover k fun h' => hy (h' ▸ rfl)
      exact ⟨k', show 𝓛.e (index k') = 𝓛.e k by rw [hk']⟩
  have hR : (fun i => subst c₁ (witness_and_props.R i)) = Function.update (fun i => subst c₀ (𝓛.R i)) (𝓛.e j₀)
      (rename Subtype.val (List.foldr (fun i P => pderiv i P) (rename toT H) ℓ)) := by
    funext i
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D (𝓛.e j₀)) = _
      rw [Function.update_self]
      show aeval (Sum.elim (fun k => C (c' k)) X) (iterated_pderiv_list ((ℓ.map Subtype.val).map Sum.inr)
        (generic_polynomial_construction 𝓛.γ 𝓛.e g)) = rename Subtype.val (iterated_pderiv_list ℓ (rename toT H))
      rw [aeval_commutes_iterated_derivative, rename_commutes_with_iterated_pderiv_height_bound_conjectures_and_lattice_reduction Subtype.val_injective, rename_rename]
      exact congrArg _ (subst_rename_coefficient_identity c₀ 𝓛.e H h_property_2)
    · rw [Function.update_of_ne hi]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i) = _
      rw [Function.update_of_ne hi, subst_rename_sum_inl_identity]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i, ring_hom_from_pq c₁ x (witness_and_props.ρ i) = ring_hom_from_pq c₀ x (𝓛.ρ i) := fun i => by
    show ring_hom_from_pq c' x (rename (Sum.map Sum.inl id) (𝓛.ρ i)) = _
    simp only [c', eval_rename_sum_inl_identity]
  have diophantine_last : (fun i => subst c₁ (witness_and_props.ρ i)) = fun i => subst c₀ (𝓛.ρ i) :=
    funext fun i => by
      show subst c' (rename (Sum.map Sum.inl id) (𝓛.ρ i)) = _
      simp only [c', subst_rename_sum_inl_identity]
  have htan : ∀ v, tangent_direction_condition witness_and_props c₁ x v ↔ tangent_direction_condition 𝓛 c₀ x v := fun v => by
    unfold tangent_direction_condition
    refine forall_congr' fun i => ?_
    show ∑ l, ring_hom_from_pq c' x (pderiv (Sum.inr l) (rename (Sum.map Sum.inl id) (𝓛.ρ i))) * v l = 0 ↔ _
    simp only [c', pderiv_commutes_rename_sum_inl, eval_rename_sum_inl_identity]
  have h_jacobian_val_bounds : jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map witness_and_props.e) (fun i => subst c₁ (witness_and_props.R i)) (x ∘ Sum.inl) := by
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, hR]; exact h_k_g_snd
  have height_bound_bilinear : ∀ i, i ≠ 𝓛.e j₀ → ∀ l, ring_hom_from_pq c₁ (x ∘ Sum.inl) (pderiv (Sum.inr l) (witness_and_props.R i)) =
      ring_hom_from_pq c₀ (x ∘ Sum.inl) (pderiv (Sum.inr l) (𝓛.R i)) := fun i hi l => by
    show ring_hom_from_pq c' _ (pderiv _ (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i)) = _
    rw [Function.update_of_ne hi, pderiv_commutes_rename_sum_inl, eval_rename_sum_inl_identity]
  obtain ⟨A', hA'⟩ := transfer_matrix_factorization (witness_and_props := witness_and_props) h_extra_37 j₀ index h_third kernel_nonzero (fun k => rfl) hcover house_zero_eq_zero_house_function_and_theta_polynomials diophantine_last htan h_jacobian_val_bounds height_bound_bilinear
  have hB : bounded_height_number_field_conditions ((g + 1) ^ 𝓛.s + (𝓛.s * g + 1)) (generic_polynomial_construction 𝓛.γ 𝓛.e g) :=
    ⟨(totalDegree_bound_of_constructed_poly _).trans (Nat.le_add_left _ _),
      (card_support_bound_of_constructed_poly _).trans ((Nat.lt_two_pow_self).le.trans
        (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))⟩
  have hinj : Function.Injective (Sum.map (Sum.inl : 𝓛.γ → 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))) (id : σ → σ)) :=
    Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩
  have coeff_zero_injective : Function.Injective (Sum.map (Sum.inl : 𝓛.γ → 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1)))
      (id : σ ⊕ Fin r → σ ⊕ Fin r)) :=
    Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩
  have h_g_le_n : g ≤ G' g := by omega
  refine ⟨witness_and_props, c₁, A', ⟨?_, fun i => ?_, fun i => ?_⟩, hA', ?_, ?_, fun i f hf => ?_⟩
  · show card (𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))) ≤ G' g
    rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have := hS.1
    omega
  · show bounded_height_number_field_conditions (G' g) (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i)
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      refine poly_degree_monotone_algebraic_independence_bounding ?_ (iterated_derivative_height_bound_iterated_pderiv_height hB (totalDegree_bound_of_constructed_poly _) _)
      simp only [List.length_map]
      have : (𝓛.s * g + 1) + (𝓛.s * g + 1) * ℓ.length ≤ (𝓛.s * g + 1) * (g + 1) :=
        calc _ = (𝓛.s * g + 1) * (ℓ.length + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [Function.update_of_ne hi]
      exact (height_bounded_rename_iff hinj).2 (poly_degree_monotone_algebraic_independence_bounding h_g_le_n (hS.2.1 i))
  · exact (height_bounded_rename_iff coeff_zero_injective).2 (poly_degree_monotone_algebraic_independence_bounding h_g_le_n (hS.2.2 i))
  · show J.card < 𝓛.s
    have := Finset.card_erase_lt_of_mem (Finset.mem_univ j₀)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  · show 1 + ∑ k, ht (c' k) ≤ 1 + ∑ k, ht (c₀ k) + G' g * h
    rw [Fintype.sum_sum_type]
    simp only [c', Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ E : Fin 𝓛.s → Fin (g + 1), ht (H.coeff (fin_to_finsupp_degree_vector E)) ≤ ((g + 1) ^ 𝓛.s : ℕ) * h := by
      refine (Finset.sum_le_sum fun E _ => polynomial_eval_result _).trans ?_
      simp
    have h2 : (((g + 1) ^ 𝓛.s : ℕ) : ℝ) * h ≤ G' g * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : (g + 1) ^ 𝓛.s ≤ G' g)) h0
    linarith
  · show rename (Sum.map Sum.inl id) (𝓛.ρ i) = _
    rw [hf, rename_rename]
    rfl

end bounded_height_framework_2.additive_point_functor
