module

public import Proofs.lattice_data_approximation
public import Proofs.empty_module_10

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace lattice_data
open adelic_structure
variable {A : adelic_structure} {σ : divergence_data}

section Perm
variable {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem mem_equiv_iff {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (bounded_equiv e S).1 ↔ x ∘ e ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, entropy_decomposition_determinant.base_tag_true A.M.W (equivalence_permutation_matrix ℚ e) z = z ∘ e.symm := fun z => by
    funext k
    classical
    simp [mulVec_apply_x, equivalence_permutation_matrix, ← Equiv.eq_symm_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [key]
    simpa [Function.comp_def] using hz
  · intro h
    exact ⟨x ∘ e, h, by rw [key]; funext k; simp⟩

theorem distance_equivariant (d : entropy_structure A) (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'} (hS : A.sub_module_closure_inductive S)
    {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1) (ht : ∀ k i, t' k (e i) = t k i) :
    d.entropy_adjusted_by_matrix S' t' = d.entropy_adjusted_by_matrix S t := by
  have h₁ : S' = bounded_equiv e S := matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => (hm x).trans mem_equiv_iff.symm
  have h₂ : t' = t.submatrix (Equiv.refl κ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.d_invariant_under_equiv e (Equiv.refl κ) hS]

def perm_preserves_agreement_sets (g : Matrix ι ι' ℚ) (S' : A.M.Sub ι') (t' : Matrix Unit ι' ℚ) (S : A.M.Sub ι)
    (t : Matrix Unit ι ℚ) : Prop :=
  ∀ x ∈ S'.1, entropy_decomposition_determinant.base_tag_true A.M.W g x ∈ S.1 ∧ entropy_decomposition_determinant.base_tag_true A.M.W t' x = entropy_decomposition_determinant.base_tag_true A.M.W t (entropy_decomposition_determinant.base_tag_true A.M.W g x)

variable {S' : A.M.Sub ι'} {t' : Matrix Unit ι' ℚ} {S : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem sub_matrix_compat_iff {g : Matrix ι ι' ℚ} : perm_preserves_agreement_sets g S' t' S t ↔
    (S'.map g : A.M.Sub ι) ≤ S ∧ S' ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (t' - t * g) ⊥ := by
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap]
  simp only [perm_preserves_agreement_sets, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_le_iff_mem, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff, matrix_toLin_sub_apply, mulVec_mul_assoc, sub_eq_zero]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩, fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩

theorem sub_matrix_compat_reindex_right (e : ι' ≃ κ') {g : Matrix ι κ' ℚ} :
    perm_preserves_agreement_sets g (bounded_equiv e S') (t'.submatrix id e.symm) S t ↔ perm_preserves_agreement_sets (g.submatrix id e) S' t' S t := by
  simp only [perm_preserves_agreement_sets, mem_equiv_iff, matrix_toLin_submatrix, Function.comp_id, Equiv.symm_symm]
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have e' : (x ∘ e.symm) ∘ e = x := by funext i; simp
    simpa only [e'] using h (x ∘ e.symm) (by rwa [e'])
  · have e' : (x ∘ e) ∘ e.symm = x := by funext i; simp
    simpa only [e'] using h (x ∘ e) hx

theorem sub_matrix_compat_reindex_left (e : ι ≃ κ) {g : Matrix κ ι' ℚ} :
    perm_preserves_agreement_sets g S' t' (bounded_equiv e S) (t.submatrix id e.symm) ↔ perm_preserves_agreement_sets (g.submatrix e id) S' t' S t := by
  simp only [perm_preserves_agreement_sets, mem_equiv_iff, matrix_toLin_submatrix, Function.comp_id, Equiv.symm_symm]
  rfl
end Perm

section equiv_structure
variable {ι ι' κ κ' : ℕ → Type}

def choice_admissibility (σ : divergence_data) (g : ∀ J, Matrix (ι J) (ι' J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrix_bounded_by_entropy_decomposition_determinant (g J) (Real.exp (ε * σ.u J))

theorem _root_.entropy_decomposition_determinant.divergence_data.n_eventually_positive (σ : divergence_data) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J :=
  σ.analytic_vanishing_tendsto.eventually_gt_atTop 0

theorem bounded_matrix_exponentially_small {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ∀ J k i, |g J k i| ≤ 1) : choice_admissibility σ g := by
  intro ε hε
  filter_upwards [σ.n_eventually_positive] with J left_kernel_of_one_minus_eps k i
  exact le_trans (by exact_mod_cast h J k i) (Real.one_le_exp (by positivity))

theorem permutation_matrix_exponentially_small (f : ∀ J, ι J → ι' J) : choice_admissibility σ fun J => if_then_pick ℚ (f J) :=
  bounded_matrix_exponentially_small fun J k i => by unfold if_then_pick; split_ifs <;> simp

theorem zero_matrix_exponentially_small : choice_admissibility σ fun J => (0 : Matrix (ι J) (ι' J) ℚ) := bounded_matrix_exponentially_small fun J k i => by simp

theorem choice_admissibility.int_neg_primrec {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : choice_admissibility σ g) : choice_admissibility σ fun J => -g J :=
  fun ε hε => (h ε hε).mono fun J left_kernel_of_one_minus_eps k i => by simpa using left_kernel_of_one_minus_eps k i

theorem choice_admissibility.stack_exponentially_small {g : ∀ J, Matrix (ι J) (ι' J) ℚ} {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : choice_admissibility σ g)
    (h' : choice_admissibility σ g') : choice_admissibility σ fun J => Matrix.fromRows (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J left_kernel_of_one_minus_eps hJ' k i
  cases k with
  | inl k => exact left_kernel_of_one_minus_eps k i
  | inr k => exact hJ' k i

theorem choice_admissibility.submatrix_exponentially_small {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : choice_admissibility σ g) (f : ∀ J, κ J → ι J)
    (f' : ∀ J, κ' J → ι' J) : choice_admissibility σ fun J => (g J).submatrix (f J) (f' J) :=
  fun ε hε => (h ε hε).mono fun _ left_kernel_of_one_minus_eps _ _ => left_kernel_of_one_minus_eps _ _

variable [∀ J, Fintype (ι J)] [∀ J, Fintype (ι' J)] [∀ J, Fintype (κ J)] [∀ J, Fintype (κ' J)]

def equiv_structure (σ : divergence_data) (S' : ∀ J, A.M.Sub (ι' J)) (t' : ∀ J, Matrix Unit (ι' J) ℚ) (S : ∀ J, A.M.Sub (ι J))
    (t : ∀ J, Matrix Unit (ι J) ℚ) : Prop :=
  ∃ g : ∀ J, Matrix (ι J) (ι' J) ℚ, choice_admissibility σ g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), perm_preserves_agreement_sets (g J) (S' J) (t' J) (S J) (t J)

theorem le_iff_le_limsup {l' l : lattice_data A σ} : l' ≤ l ↔ equiv_structure σ l'.S l'.t l.S l.t := by
  simp only [equiv_structure, sub_matrix_compat_iff]
  rfl

variable {S' : ∀ J, A.M.Sub (ι' J)} {t' : ∀ J, Matrix Unit (ι' J) ℚ} {S : ∀ J, A.M.Sub (ι J)}
  {t : ∀ J, Matrix Unit (ι J) ℚ}

theorem le_column_reindex_right (e : ∀ J, ι' J ≃ κ' J) :
    equiv_structure σ (fun J => bounded_equiv (e J) (S' J)) (fun J => (t' J).submatrix id (e J).symm) S t ↔ equiv_structure σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.submatrix_exponentially_small (fun _ => id) fun J => e J, h.mono fun J => (sub_matrix_compat_reindex_right (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.submatrix_exponentially_small (fun _ => id) fun J => (e J).symm, h.mono fun J left_kernel_of_one_minus_eps => (sub_matrix_compat_reindex_right (e J)).2 ?_⟩
    simpa using left_kernel_of_one_minus_eps

theorem le_row_reindex_left (e : ∀ J, ι J ≃ κ J) :
    equiv_structure σ S' t' (fun J => bounded_equiv (e J) (S J)) (fun J => (t J).submatrix id (e J).symm) ↔ equiv_structure σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.submatrix_exponentially_small (fun J => e J) fun _ => id, h.mono fun J => (sub_matrix_compat_reindex_left (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.submatrix_exponentially_small (fun J => (e J).symm) fun _ => id, h.mono fun J left_kernel_of_one_minus_eps => (sub_matrix_compat_reindex_left (e J)).2 ?_⟩
    simpa using left_kernel_of_one_minus_eps

theorem canonical_le_limsup {w r n} {l : lattice_data A σ} : of_fintype_sum S t w r n ≤ l ↔ equiv_structure σ S t l.S l.t :=
  le_iff_le_limsup.trans (le_column_reindex_right _)

theorem limsup_le_canonical {w r n} {l : lattice_data A σ} : l ≤ of_fintype_sum S t w r n ↔ equiv_structure σ l.S l.t S t :=
  le_iff_le_limsup.trans (le_row_reindex_left _)

theorem canonical_le_canonical {w r n w' r' n'} : (of_fintype_sum S' t' w' r' n' : lattice_data A σ) ≤ of_fintype_sum S t w r n ↔ equiv_structure σ S' t' S t :=
  canonical_le_limsup.trans (le_row_reindex_left _)

theorem neg_phase_le_limsup {φ : ℝ} {l : lattice_data A σ} : shift_label (-φ) o ≤ l ↔
    equiv_structure σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => exp_approx_rational (σ.u J) (-φ) • 1) l.S l.t :=
  le_iff_le_limsup.trans (le_column_reindex_right (S' := fun _ => (⊤ : A.M.Sub Unit))
    (t' := fun J => exp_approx_rational (σ.u J) (-φ) • 1) fun _ => Fintype.equivFin Unit)

theorem neg_phi_bound_iff_subunit_condition {φ : ℝ} {w r n} : shift_label (-φ) o ≤ (of_fintype_sum S t w r n : lattice_data A σ) ↔
    equiv_structure σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => exp_approx_rational (σ.u J) (-φ) • 1) S t :=
  neg_phase_le_limsup.trans (le_row_reindex_left _)

theorem evaluation_preserved_under_construction (d : entropy_structure A) {w r n} (J : ℕ) :
    d.entropy_adjusted_by_matrix ((of_fintype_sum S t w r n : lattice_data A σ).S J) ((of_fintype_sum S t w r n : lattice_data A σ).t J) = d.entropy_adjusted_by_matrix (S J) (t J) :=
  d.d_invariant_under_equiv (Fintype.equivFin (ι J)) (Equiv.refl Unit) (w J) (t J)
end equiv_structure

section Window
variable {κ : Type} [Fintype κ]

theorem membership_in_sup_submodule_iff (l : κ → lattice_data A σ) (J : ℕ) (x) :
    x ∈ (pi_submodule_of_family Unit l J).1 ↔ ∀ i, (fun a => x (.inl ⟨i, a⟩)) ∈ ((l i).S J).1 := by
  classical
  rw [pi_submodule_of_family, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup, ← Finset.inf_univ_eq_iInf, and_iff_left (matroid_structure_entropy_decomposition_determinant_2.Sub.top_sub_contains_all _)]
  refine (matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_inf_mem_iff_submodule_lattice_operations_3 (M := A.M.tomatroid_structure_entropy_decomposition_determinant_2)).trans ?_
  refine forall_congr' fun i => ?_
  rw [imp_iff_right (Finset.mem_univ i)]
  refine matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap.trans ?_
  congr! 1
  funext a
  simp [entropy_decomposition_determinant.base_tag_true]

variable {d : entropy_structure A} (R : (filtration_matroid d σ).Real)

theorem tendsto_of_family_with_index_equiv (φ : ℝ) (l : κ → lattice_data A σ) {ι : ℕ → Type} [∀ J, Fintype (ι J)]
    (e : ∀ J, (Σ i, Fin ((l i).m J)) ≃ ι J) (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (hS : ∀ J x, x ∈ (S J).1 ↔ ∀ i, (fun a => x (e J ⟨i, a⟩)) ∈ ((l i).S J).1)
    (ht : ∀ J i a, t J () (e J ⟨i, a⟩) = (l i).t J () a) :
    Tendsto (fun J => d.entropy_adjusted_by_matrix (sub_equiv_congr (S J) ⊤) (Matrix.fromCols (t J) (exp_approx_rational (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.tonorm_structure_entropy_decomposition_determinant.atom_2 (R.C.shift_join φ (Finset.univ.sup fun i => R.U (l i))))) := by
  have span : matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image (Matrix.of fun (_ : Unit) (_ : κ) => (1 : ℤ)) (fun i => R.U (l i)) =
      Finset.univ.sup fun i => R.U (l i) :=
    Finset.sup_congr rfl fun i _ => matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one (R.U (l i)) ▸ congrArg (matroid_structure_entropy_decomposition_determinant_2.Sub.map · _) (by ext; simp)
  rw [← span, R.value]
  refine (normalized_distance_converges d φ _ l).congr fun J => ?_
  congr 1
  refine (distance_equivariant d ((e J).sumCongr (Equiv.refl Unit)) (submodule_is_valid l J) (fun x => ?_) ?_).symm
  · rw [membership_in_sup_submodule_iff, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup, and_iff_left (matroid_structure_entropy_decomposition_determinant_2.Sub.top_sub_contains_all _), hS]
    rfl
  · rintro ⟨⟩ (⟨i, a⟩ | ⟨⟩) <;> simp [matrix_from_lattice_and_int, ht, Matrix.fromCols]

theorem tendsto_of_constructed_object (φ : ℝ) {ι : ℕ → Type} [∀ J, Fintype (ι J)] {S : ∀ J, A.M.Sub (ι J)}
    {t : ∀ J, Matrix Unit (ι J) ℚ} {w r n} :
    Tendsto (fun J => d.entropy_adjusted_by_matrix (sub_equiv_congr (S J) ⊤) (Matrix.fromCols (t J) (exp_approx_rational (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.tonorm_structure_entropy_decomposition_determinant.atom_2 (R.C.shift_join φ (R.U (of_fintype_sum S t w r n))))) := by
  have h := tendsto_of_family_with_index_equiv R φ (fun _ : Unit => of_fintype_sum S t w r n)
    (fun J => (Equiv.uniqueSigma _).trans (Fintype.equivFin (ι J)).symm) S t (fun J x => ?_) fun J i a => rfl
  · simpa using h
  · refine Iff.trans ?_ Unique.forall_iff.symm
    refine Iff.trans ?_ mem_equiv_iff.symm
    congr! 1
    funext i
    exact congrArg x ((Fintype.equivFin (ι J)).symm_apply_apply i).symm

theorem tendsto_of_pair_sup (φ : ℝ) (l l' : lattice_data A σ) :
    Tendsto (fun J => d.entropy_adjusted_by_matrix (sub_equiv_congr (sub_equiv_congr (l.S J) (l'.S J)) ⊤) (Matrix.fromCols (Matrix.fromCols (l.t J) (l'.t J))
      (exp_approx_rational (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) / σ.u J) σ.𝒰
      (𝓝 (R.C.tonorm_structure_entropy_decomposition_determinant.atom_2 (R.C.shift_join φ (R.U l ⊔ R.U l')))) := by
  let e : ∀ J, (Σ b : Bool, Fin ((cond b l l').m J)) ≃ Fin (l.m J) ⊕ Fin (l'.m J) := fun J =>
    { toFun := fun p => match p with
        | ⟨true, a⟩ => .inl a
        | ⟨false, a⟩ => .inr a
      invFun := Sum.elim (fun a => ⟨true, a⟩) fun a => ⟨false, a⟩
      left_inv := by rintro ⟨_ | _, a⟩ <;> rfl
      right_inv := by rintro (a | a) <;> rfl }
  have h := tendsto_of_family_with_index_equiv R φ (fun b => cond b l l') e (fun J => sub_equiv_congr (l.S J) (l'.S J))
    (fun J => Matrix.fromCols (l.t J) (l'.t J)) (fun J x => ?_) (by rintro J (_ | _) a <;> rfl)
  · simpa using h
  · rw [Bool.forall_bool, and_comm]
    rfl
end Window

end lattice_data
end entropy_decomposition_determinant
