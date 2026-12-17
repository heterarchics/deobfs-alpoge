module

public import Proofs.lattice_data_approximation
public import Proofs.empty_module_7

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace lattice_data
open matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} {σ : divergence_data}

section Perm
variable {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem mem_reindex_iff_comp {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (perm_2 e S).1 ↔ x ∘ e ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, entropy_decomposition_determinant.multiplicative_action_instance A.M.W (equivalence_permutation_matrix ℚ e) z = fun k => z (e.symm k) :=
    matrix_selection_composition e.symm _ (fun k => by simp [equivalence_permutation_matrix]) fun k i h => by
      simp [equivalence_permutation_matrix, ← Equiv.eq_symm_apply, h]
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.trans ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨z, hz, rfl⟩
    simpa [key, Function.comp_def] using hz
  · simp [key, Function.comp_def]
theorem dominant_weight_invariance_under_equiv (d : entropy_structure A) (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'} (hS : A.sub_module_closure_inductive S)
    {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) :
    d.entropy_adjusted_by_matrix S' t' = d.entropy_adjusted_by_matrix S t := by
  have h₁ : S' = perm_2 e S := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_ext_submodule_lattice_operations fun x => (hm x).trans mem_reindex_iff_comp.symm
  have h₂ : t' = t.submatrix (Equiv.refl κ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.index_relabeling_invariance_height_and_prime_bounds e (Equiv.refl κ) hS]
def perm_preserves_agreement_sets (g : Matrix ι ι' ℚ) (S' : A.M.Sub ι') (t' : Matrix Unit ι' ℚ) (S : A.M.Sub ι)
    (t : Matrix Unit ι ℚ) : Prop :=
  ∀ x ∈ S'.1, entropy_decomposition_determinant.multiplicative_action_instance A.M.W g x ∈ S.1 ∧ entropy_decomposition_determinant.multiplicative_action_instance A.M.W t' x = entropy_decomposition_determinant.multiplicative_action_instance A.M.W t (entropy_decomposition_determinant.multiplicative_action_instance A.M.W g x)

variable {S' : A.M.Sub ι'} {t' : Matrix Unit ι' ℚ} {S : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem approx_condition_iff {g : Matrix ι ι' ℚ} : perm_preserves_agreement_sets g S' t' S t ↔
    (S'.map g : A.M.Sub ι) ≤ S ∧ S' ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (t' - t * g) ⊥ := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2]
  simp only [perm_preserves_agreement_sets, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_le_iff_mem, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x, matrix_vec_mul_sub, action_composition_group_action_height_bounds_2,
    sub_eq_zero]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩,
    fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
theorem approx_reindex_right (e : ι' ≃ κ') {g : Matrix ι κ' ℚ} :
    perm_preserves_agreement_sets g (perm_2 e S') (t'.submatrix id e.symm) S t ↔ perm_preserves_agreement_sets (g.submatrix id e) S' t' S t := by
  unfold perm_preserves_agreement_sets
  refine ⟨fun h x hx => ?_, fun h y hy => ?_⟩
  · simpa [matrix_vec_mul_submatrix, Function.comp_def] using
      h (x ∘ e.symm) (mem_reindex_iff_comp.2 (by simpa [Function.comp_def] using hx))
  · simpa [matrix_vec_mul_submatrix, Function.comp_def] using h (y ∘ e) (mem_reindex_iff_comp.1 hy)
theorem approx_reindex_left (e : ι ≃ κ) {g : Matrix κ ι' ℚ} :
    perm_preserves_agreement_sets g S' t' (perm_2 e S) (t.submatrix id e.symm) ↔ perm_preserves_agreement_sets (g.submatrix e id) S' t' S t := by
  unfold perm_preserves_agreement_sets
  have hg : ∀ x, entropy_decomposition_determinant.multiplicative_action_instance A.M.W (g.submatrix e id) x = entropy_decomposition_determinant.multiplicative_action_instance A.M.W g x ∘ e :=
    fun x => funext fun k => rfl
  refine forall₂_congr fun x _ => ?_
  rw [hg, mem_reindex_iff_comp, matrix_vec_mul_submatrix, Equiv.symm_symm, Function.comp_id]
end Perm

section morphism_structure
variable {ι ι' κ κ' : ℕ → Type}

def choice_admissibility (σ : divergence_data) (g : ∀ J, Matrix (ι J) (ι' J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrix_bounded_by_entropy_decomposition_determinant (g J) (Real.exp (ε * σ.u J))

private theorem bounded_iff_zero {g : ∀ J, Matrix (ι J) (ι' J) ℚ} :
    choice_admissibility σ g ↔ approximate_embedding_pairing.subexponential_matrix σ 0 g := by
  simp only [choice_admissibility, approximate_embedding_pairing.subexponential_matrix, zero_add]
theorem _root_.entropy_decomposition_determinant.divergence_data.n_eventually_positive (σ : divergence_data) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J := by
  exact approximate_embedding_pairing.eventually_t_le_lam_le_J σ
theorem bounded_of_entrywise_bound {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ∀ J k i, |g J k i| ≤ 1) :
    choice_admissibility σ g := by
  exact bounded_iff_zero.2 (approximate_embedding_pairing.uniformly_bounded_implies_zero_growth (C := 1) fun J k i => by exact_mod_cast h J k i)
theorem bounded_of_permutation_matrix (f : ∀ J, ι J → ι' J) : choice_admissibility σ fun J => ite_choice ℚ (f J) := by
  exact bounded_iff_zero.2 (approximate_embedding_pairing.permutation_matrix_zero_growth f)
theorem bounded_zero_matrix : choice_admissibility σ fun J => (0 : Matrix (ι J) (ι' J) ℚ) := by
  exact bounded_iff_zero.2 approximate_embedding_pairing.zero_matrix_zero_growth
theorem choice_admissibility.neg_2 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : choice_admissibility σ g) : choice_admissibility σ fun J => -g J := by
  exact fun ε hε => (h ε hε).mono fun J left_kernel_of_one_minus_eps k i => by simpa using left_kernel_of_one_minus_eps k i
theorem choice_admissibility.bounded_from_rows_lattice_data_construction {g : ∀ J, Matrix (ι J) (ι' J) ℚ} {g' : ∀ J, Matrix (κ J) (ι' J) ℚ}
    (h : choice_admissibility σ g)
    (h' : choice_admissibility σ g') : choice_admissibility σ fun J => Matrix.fromRows (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J h h' k i
  cases k
  exacts [h _ _, h' _ _]
theorem choice_admissibility.bounded_submatrix {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : choice_admissibility σ g) (f : ∀ J, κ J → ι J)
    (f' : ∀ J, κ' J → ι' J) : choice_admissibility σ fun J => (g J).submatrix (f J) (f' J) := by
  exact fun ε hε => (h ε hε).mono fun J left_kernel_of_one_minus_eps k i => left_kernel_of_one_minus_eps _ _
variable [∀ J, Fintype (ι J)] [∀ J, Fintype (ι' J)] [∀ J, Fintype (κ J)] [∀ J, Fintype (κ' J)]

def morphism_structure (σ : divergence_data) (S' : ∀ J, A.M.Sub (ι' J)) (t' : ∀ J, Matrix Unit (ι' J) ℚ)
    (S : ∀ J, A.M.Sub (ι J))
    (t : ∀ J, Matrix Unit (ι J) ℚ) : Prop :=
  ∃ g : ∀ J, Matrix (ι J) (ι' J) ℚ, choice_admissibility σ g ∧
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), perm_preserves_agreement_sets (g J) (S' J) (t' J) (S J) (t J)

theorem le_iff_approx {l' l : lattice_data A σ} : l' ≤ l ↔ morphism_structure σ l'.S l'.t l.S l.t := by
  exact exists_congr fun g =>
    and_congr Iff.rfl (eventually_congr (.of_forall fun J => approx_condition_iff.symm))
variable {S' : ∀ J, A.M.Sub (ι' J)} {t' : ∀ J, Matrix Unit (ι' J) ℚ} {S : ∀ J, A.M.Sub (ι J)}
  {t : ∀ J, Matrix Unit (ι J) ℚ}

theorem approx_le_reindex (e : ∀ J, ι' J ≃ κ' J) :
    morphism_structure σ (fun J => perm_2 (e J) (S' J)) (fun J => (t' J).submatrix id (e J).symm) S t ↔
      morphism_structure σ S' t' S t := by
  exact ⟨fun ⟨g, hg, hc⟩ => ⟨_, hg.bounded_submatrix (fun _ => id) fun J => e J,
    hc.mono fun J h => (approx_reindex_right (e J)).1 h⟩, fun ⟨g, hg, hc⟩ => ⟨_,
    hg.bounded_submatrix (fun _ => id) fun J => (e J).symm,
    hc.mono fun J h => (approx_reindex_right (e J)).2 (by simpa using h)⟩⟩
theorem equivalence_invariant_under_index_equiv (e : ∀ J, ι J ≃ κ J) :
    morphism_structure σ S' t' (fun J => perm_2 (e J) (S J)) (fun J => (t J).submatrix id (e J).symm) ↔
      morphism_structure σ S' t' S t := by
  exact ⟨fun ⟨g, hg, hc⟩ => ⟨_, hg.bounded_submatrix (fun J => e J) fun _ => id,
    hc.mono fun J h => (approx_reindex_left (e J)).1 h⟩, fun ⟨g, hg, hc⟩ => ⟨_,
    hg.bounded_submatrix (fun J => (e J).symm) fun _ => id,
    hc.mono fun J h => (approx_reindex_left (e J)).2 (by simpa using h)⟩⟩
theorem le_iff_relation_lower_bound {w r n} {l : lattice_data A σ} : of_exists_and_bound S t w r n ≤ l ↔ morphism_structure σ S t l.S l.t := by
  exact le_iff_approx.trans (approx_le_reindex fun J => Fintype.equivFin (ι J))
theorem le_iff_relation_upper_bound {w r n} {l : lattice_data A σ} : l ≤ of_exists_and_bound S t w r n ↔ morphism_structure σ l.S l.t S t := by
  exact le_iff_approx.trans (equivalence_invariant_under_index_equiv fun J => Fintype.equivFin (ι J))
theorem canonical_le_iff_relation {w r n w' r' n'} :
    (of_exists_and_bound S' t' w' r' n' : lattice_data A σ) ≤ of_exists_and_bound S t w r n ↔ morphism_structure σ S' t' S t := by
  exact le_iff_approx.trans ((approx_le_reindex fun J => Fintype.equivFin (ι' J)).trans
    (equivalence_invariant_under_index_equiv fun J => Fintype.equivFin (ι J)))
theorem neg_phi_bound_iff_relation {φ : ℝ} {l : lattice_data A σ} : coprimality_of_Z_up (-φ) o ≤ l ↔
    morphism_structure σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => exp_approx_rational (σ.u J) (-φ) • 1) l.S l.t := by
  refine le_iff_approx.trans (Iff.trans ?_ (approx_le_reindex fun _ => Fintype.equivFin Unit))
  simp only [coprimality_of_Z_up, o, sub_2, of_exists_and_bound, Matrix.submatrix_smul, Pi.smul_apply]
  exact Iff.rfl
theorem neg_phi_bound_canonical_iff_relation {φ : ℝ} {w r n} : coprimality_of_Z_up (-φ) o ≤ (of_exists_and_bound S t w r n : lattice_data A σ) ↔
    morphism_structure σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => exp_approx_rational (σ.u J) (-φ) • 1) S t := by
  exact neg_phi_bound_iff_relation.trans (equivalence_invariant_under_index_equiv fun J => Fintype.equivFin (ι J))
theorem derivative_invariant_under_canonical (d : entropy_structure A) {w r n} (J : ℕ) :
    d.entropy_adjusted_by_matrix ((of_exists_and_bound S t w r n : lattice_data A σ).S J) ((of_exists_and_bound S t w r n : lattice_data A σ).t J) =
      d.entropy_adjusted_by_matrix (S J) (t J) := by
  exact dominant_weight_invariance_under_equiv d (Fintype.equivFin (ι J)) (w J)
    (fun _ => mem_reindex_iff_comp) fun _ i => congrArg (t J _) (Equiv.symm_apply_apply _ i)
end morphism_structure

section Window
variable {κ : Type} [Fintype κ]

theorem membership_in_superset_componentwise (l : κ → lattice_data A σ) (J : ℕ) (x) :
    x ∈ (direct_sum_subspace Unit l J).1 ↔ ∀ i, (fun a => x (.inl ⟨i, a⟩)) ∈ ((l i).S J).1 := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup.trans ((and_iff_left (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_top_submodule_lattice_operations_2 _)).trans ?_)
  rw [← Finset.inf_univ_eq_iInf]
  refine (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_mem_iff_submodule_lattice_operations_4 (M := A.M.tomatroid_structure_entropy_decomposition_determinant_4)).trans (forall_congr' fun i => ?_)
  rw [imp_iff_right (Finset.mem_univ i)]
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.trans (Iff.of_eq (congrArg (· ∈ ((l i).S J).1) ?_))
  refine matrix_selection_composition (R := ℚ) (W := A.M.W) (fun a => (⟨i, a⟩ : Σ i, Fin ((l i).m J))) _
    (fun a => ?_) (fun a p h => ?_) _
  exacts [if_pos rfl, if_neg h]
variable {d : entropy_structure A} (R : (filtration_matroid d σ).Real)

theorem tendsto_of_family_with_equivalence (φ : ℝ) (l : κ → lattice_data A σ) {ι : ℕ → Type} [∀ J, Fintype (ι J)]
    (e : ∀ J, (Σ i, Fin ((l i).m J)) ≃ ι J) (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (hS : ∀ J x, x ∈ (S J).1 ↔ ∀ i, (fun a => x (e J ⟨i, a⟩)) ∈ ((l i).S J).1)
    (ht : ∀ J i a, t J () (e J ⟨i, a⟩) = (l i).t J () a) :
    Tendsto (fun J => d.entropy_adjusted_by_matrix (finsum_is_O_of_each_is_O (S J) ⊤)
      (Matrix.fromCols (t J) (exp_approx_rational (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.C.holds_for_small_eta φ (Finset.univ.sup fun i => R.U (l i))))) := by
  have span : matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image (fun _ _ => (1 : ℤ) : Matrix Unit κ ℤ) (fun i => R.U (l i)) =
      Finset.univ.sup fun i => R.U (l i) := Finset.sup_congr rfl fun i _ => matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self _
  rw [← span, R.value φ (fun _ _ => (1 : ℤ) : Matrix Unit κ ℤ) l]
  refine (normalized_distance_converges d φ _ l).congr fun J => congrArg (· / σ.u J) (dominant_weight_invariance_under_equiv d
    (Equiv.sumCongr (e J) (Equiv.refl Unit)) (direct_sum_subspace_is_word l J) (fun x => matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup.trans
      ((and_iff_left (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_top_submodule_lattice_operations_2 _)).trans ((hS J _).trans
        (membership_in_superset_componentwise l J (x ∘ Equiv.sumCongr (e J) (Equiv.refl Unit))).symm))) ?_).symm
  rintro ⟨⟩ (⟨i, a⟩ | ⟨⟩) <;> simp [matrix_from_lattice_and_int, Matrix.fromCols, ht]
theorem tendsto_of_canonical_element (φ : ℝ) {ι : ℕ → Type} [∀ J, Fintype (ι J)] {S : ∀ J, A.M.Sub (ι J)}
    {t : ∀ J, Matrix Unit (ι J) ℚ} {w r n} :
    Tendsto (fun J => d.entropy_adjusted_by_matrix (finsum_is_O_of_each_is_O (S J) ⊤)
      (Matrix.fromCols (t J) (exp_approx_rational (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.C.holds_for_small_eta φ (R.U (of_exists_and_bound S t w r n))))) := by
  have := tendsto_of_family_with_equivalence R φ (fun _ : Unit => (of_exists_and_bound S t w r n : lattice_data A σ))
    (fun J => Equiv.trans ⟨Sigma.snd, fun x => ⟨(), x⟩, fun _ => rfl, fun _ => rfl⟩
      (Fintype.equivFin (ι J)).symm) S t (fun J x => by
      have e : x ∘ ((Fintype.equivFin (ι J)).symm ∘ Fintype.equivFin (ι J)) = x := by simp
      exact ⟨fun h _ => mem_reindex_iff_comp.2 (e.symm ▸ h), fun h => e ▸ mem_reindex_iff_comp.1 (h ())⟩)
    fun J i a => rfl
  simpa only [Finset.univ_unique, Finset.sup_singleton] using this
theorem tendsto_of_join_two_elements (φ : ℝ) (l l' : lattice_data A σ) :
    Tendsto (fun J => d.entropy_adjusted_by_matrix (finsum_is_O_of_each_is_O (finsum_is_O_of_each_is_O (l.S J) (l'.S J)) ⊤)
      (Matrix.fromCols (Matrix.fromCols (l.t J) (l'.t J))
      (exp_approx_rational (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) / σ.u J) σ.𝒰
      (𝓝 (R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.C.holds_for_small_eta φ (R.U l ⊔ R.U l')))) := by
  have := tendsto_of_family_with_equivalence R φ (fun b : Bool => bif b then l else l')
    (ι := fun J => Fin (l.m J) ⊕ Fin (l'.m J))
    (fun J => ⟨fun | ⟨true, a⟩ => .inl a | ⟨false, a⟩ => .inr a,
      Sum.elim (fun a => ⟨true, a⟩) fun a => ⟨false, a⟩,
      by rintro ⟨_ | _, a⟩ <;> rfl, by rintro (a | a) <;> rfl⟩)
    (fun J => finsum_is_O_of_each_is_O (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J x => by rw [Bool.forall_bool]; exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup.trans and_comm)
    fun J b a => by cases b <;> rfl
  simpa only [Fintype.univ_bool, Finset.sup_insert, Finset.sup_singleton, cond_true,
    cond_false] using this
end Window

end lattice_data
end entropy_decomposition_determinant
