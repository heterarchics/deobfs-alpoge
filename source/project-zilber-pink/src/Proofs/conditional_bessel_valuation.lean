module

public import Proofs.independent_poly_bilinear
public import Proofs.renaming_agreement_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

variable {A : matroid_structure_entropy_decomposition_determinant_3} {σ : Type}

theorem foldr_preserves_support {Γ : Type} (Z : saturation_set → Γ) (u : σ → A.M.F) (l : List σ) (hu : ∀ j ∈ l, stabilizer_of_coloring Z (u j)) :
    stabilizer_of_coloring Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (fixed_set_of_cocycle_nonempty_closed Z).1.zero
  | cons j l ih =>
    exact (fixed_set_of_cocycle_nonempty_closed Z).1.box _ (hu j (by simp)) _ (ih fun k hk => hu k (by simp [hk]))

theorem val_zero_under_fold (u : σ → A.M.F) (hu : ∀ j, (u j).step_mean = 0) (l : List σ) :
    ((l.map u).foldr (· ⊞₂ ·) 0).step_mean = 0 := by
  induction l with
  | nil => exact step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
  | cons j l ih => simp only [List.map_cons, List.foldr_cons]; rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hu j, ih, add_zero]

theorem val_monotone_finset {I K : Finset pair_index_type_entropy_decomposition_determinant} {x : A.M.F} (h : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I) x) (hIK : I ⊆ K) : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds K) x :=
  h.mono (kernel_distance_bounds.depends_on_implies_membership ((kernel_distance_bounds.depends_on_projection I).mono (by exact_mod_cast hIK)))

theorem indep_of_disjoint_finsets {K M : Finset pair_index_type_entropy_decomposition_determinant} (h : Disjoint K M) : Indep (coordinate_projection_probabilistic_independence_bounds K) (coordinate_projection_probabilistic_independence_bounds M) :=
  indep_of_disjoint_index_sets (kernel_distance_bounds.depends_on_projection K) (kernel_distance_bounds.depends_on_projection M) h

variable [DecidableEq σ]

theorem conditional_bessel_inequality (hI : isometry_on_units A) (ℓ : Nat.Primes) {y : A.M.F} (hy : y.step_mean = 0) (u : σ → A.M.F)
    (I : σ → Finset pair_index_type_entropy_decomposition_determinant) (hu : ∀ j, field_surj_onto A (u j)) (huf : ∀ j, stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (I j)) (u j))
    (hu0 : ∀ j, (u j).step_mean = 0) (S : Set σ) (h_y_le_u_sq : ∀ j ∈ S, fin_sum_inclusion y (u j) = 0) :
    ∀ (l : List σ) (K : Finset pair_index_type_entropy_decomposition_determinant) (x : A.M.F), (∀ j ∈ l, j ∈ S) → (∀ j ∈ l, Disjoint K (I j)) →
      l.Pairwise (fun a b => Disjoint (I a) (I b)) → stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds K) x → x.step_mean = 0 →
      (A.pl ℓ).b y ((A.pl ℓ).nonunit_iff_valuation_lt_one x) ≤ (A.pl ℓ).b y ((A.pl ℓ).nonunit_iff_valuation_lt_one (x ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)) := by
  intro l
  induction l with
  | nil => intro K x _ _ _ _ _; simp
  | cons j l ih =>
    intro K x hS hK hp hx hx0
    simp only [List.map_cons, List.foldr_cons]
    rw [List.pairwise_cons] at hp
    have hKM : Disjoint K (I j ∪ l.toFinset.biUnion I) := Finset.disjoint_union_right.mpr
      ⟨hK j (by simp), (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hK k (by simp [List.mem_toFinset.mp hk])⟩
    have h_stabilizer_fixed_2 : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (I j ∪ l.toFinset.biUnion I)) (u j) := val_monotone_finset (huf j) Finset.subset_union_left
    have adjoin_le_sup : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (I j ∪ l.toFinset.biUnion I)) ((l.map u).foldr (· ⊞₂ ·) 0) :=
      foldr_preserves_support _ u l fun k hk => val_monotone_finset (huf k)
        ((Finset.subset_biUnion_of_mem I (List.mem_toFinset.mpr hk)).trans Finset.subset_union_right)
    have h_final_property := (dist_add_indep_eq (indep_of_disjoint_finsets hKM) (zero_norm_implies_special_property hx0) hx h_stabilizer_fixed_2 adjoin_le_sup).2
    rw [h_final_property]
    obtain ⟨p, hp1, hp2⟩ := hu j
    have j_not_in_k : Disjoint (I j) K := (hK j (by simp)).symm
    have hoff := indep_bilinear_inequality hI ℓ (indep_of_disjoint_finsets j_not_in_k) hp1 (by rw [hp2]; exact huf j) hx hx0 hy
    rw [hp2, h_y_le_u_sq j (hS j (by simp)), add_zero] at hoff
    refine hoff.trans (ih (K ∪ I j) (x ⊞₂ u j) (fun k hk => hS k (by simp [hk]))
      (fun k hk => Finset.disjoint_union_left.mpr ⟨hK k (by simp [hk]), hp.1 k hk⟩) hp.2
      ((fixed_set_of_cocycle_nonempty_closed _).1.box _ (val_monotone_finset hx Finset.subset_union_left) _
        (val_monotone_finset (huf j) Finset.subset_union_right)) (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hx0, hu0 j, add_zero]))

theorem single_index_bessel_inequality (hI : isometry_on_units A) (ℓ : Nat.Primes) {y : A.M.F} (hy : y.step_mean = 0) (u : σ → A.M.F)
    (I : σ → Finset pair_index_type_entropy_decomposition_determinant) (hu : ∀ j, field_surj_onto A (u j)) (huf : ∀ j, stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (I j)) (u j))
    (hu0 : ∀ j, (u j).step_mean = 0) (i : σ) (h_y_le_u_sq : ∀ j, j ≠ i → fin_sum_inclusion y (u j) = 0) (J : Finset pair_index_type_entropy_decomposition_determinant) (ρ : A.M.F)
    (hρ : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds J) ρ) (h_delta_bound_3 : ρ.step_mean = 0) :
    ∀ l : List σ, i ∈ l → l.Nodup → (∀ j ∈ l, Disjoint J (I j)) → l.Pairwise (fun a b => Disjoint (I a) (I b)) →
      (A.pl ℓ).b y ((A.pl ℓ).nonunit_iff_valuation_lt_one (u i ⊞₂ ρ)) ≤
        (A.pl ℓ).b y ((A.pl ℓ).nonunit_iff_valuation_lt_one ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ)) := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons j l ih =>
    intro hi hnd left_kernel_of_one_minus_eps hp
    simp only [List.map_cons, List.foldr_cons]
    rw [List.pairwise_cons] at hp
    rw [List.nodup_cons] at hnd
    have param_ineq_result : Disjoint J (l.toFinset.biUnion I) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => left_kernel_of_one_minus_eps k (by simp [List.mem_toFinset.mp hk])
    have hjl : Disjoint (I j) (l.toFinset.biUnion I) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun k hk => hp.1 k (List.mem_toFinset.mp hk)
    have union_card_bound : Disjoint J (I j) := left_kernel_of_one_minus_eps j (by simp)
    have h_eval_factor : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds (l.toFinset.biUnion I)) ((l.map u).foldr (· ⊞₂ ·) 0) :=
      foldr_preserves_support _ u l fun k hk => val_monotone_finset (huf k) (Finset.subset_biUnion_of_mem I (List.mem_toFinset.mpr hk))
    have hF0 := val_zero_under_fold u hu0 l
    by_cases hji : j = i
    · subst hji
      have hM : Disjoint J (I j ∪ l.toFinset.biUnion I) := Finset.disjoint_union_right.mpr ⟨union_card_bound, param_ineq_result⟩
      have he : (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = (u j ⊞₂ ρ) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 := by
        calc (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ρ ⊞₂ (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := op_commutativity _ _
          _ = (ρ ⊞₂ u j) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 :=
            (dist_add_indep_eq (indep_of_disjoint_finsets hM) (zero_norm_implies_special_property h_delta_bound_3) hρ (val_monotone_finset (huf j) Finset.subset_union_left)
              (val_monotone_finset h_eval_factor Finset.subset_union_right)).2
          _ = (u j ⊞₂ ρ) ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0 := by rw [op_commutativity ρ (u j)]
      rw [he]
      exact conditional_bessel_inequality hI ℓ hy u I hu huf hu0 {k | k ≠ j} (fun k hk => h_y_le_u_sq k hk) l (I j ∪ J) (u j ⊞₂ ρ)
        (fun k hk => by rintro rfl; exact hnd.1 hk)
        (fun k hk => Finset.disjoint_union_left.mpr ⟨hp.1 k hk, left_kernel_of_one_minus_eps k (by simp [hk])⟩) hp.2
        ((fixed_set_of_cocycle_nonempty_closed _).1.box _ (val_monotone_finset (huf j) Finset.subset_union_left) _
          (val_monotone_finset hρ Finset.subset_union_right)) (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hu0 j, h_delta_bound_3, add_zero])
    · have zero_set_degree_bound_degree_bounds_and_linear_dependence : i ∈ l := by
        rcases List.mem_cons.mp hi with h | h
        · exact absurd h.symm hji
        · exact h
      have hM : Disjoint J (l.toFinset.biUnion I ∪ I j) := Finset.disjoint_union_right.mpr ⟨param_ineq_result, union_card_bound⟩
      have he : (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ) ⊞₂ u j := by
        calc (u j ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ ρ = ρ ⊞₂ ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ u j) := by
              rw [op_commutativity _ ρ, op_commutativity (u j)]
          _ = (ρ ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) ⊞₂ u j :=
            (dist_add_indep_eq (indep_of_disjoint_finsets hM) (zero_norm_implies_special_property h_delta_bound_3) hρ (val_monotone_finset h_eval_factor Finset.subset_union_left)
              (val_monotone_finset (huf j) Finset.subset_union_right)).2
          _ = ((l.map u).foldr (· ⊞₂ ·) 0 ⊞₂ ρ) ⊞₂ u j := by rw [op_commutativity ρ]
      rw [he]
      obtain ⟨p, hp1, hp2⟩ := hu j
      have j_not_in_k : Disjoint (I j) (l.toFinset.biUnion I ∪ J) := Finset.disjoint_union_right.mpr ⟨hjl, union_card_bound.symm⟩
      have hoff := indep_bilinear_inequality hI ℓ (indep_of_disjoint_finsets j_not_in_k) hp1 (by rw [hp2]; exact huf j)
        ((fixed_set_of_cocycle_nonempty_closed _).1.box _ (val_monotone_finset h_eval_factor Finset.subset_union_left) _ (val_monotone_finset hρ Finset.subset_union_right))
        (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hF0, h_delta_bound_3, add_zero]) hy
      rw [hp2, h_y_le_u_sq j hji, add_zero] at hoff
      exact (ih zero_set_degree_bound_degree_bounds_and_linear_dependence hnd.2 (fun k hk => left_kernel_of_one_minus_eps k (by simp [hk])) hp.2).trans hoff

end additive_combinatorics_sieve
