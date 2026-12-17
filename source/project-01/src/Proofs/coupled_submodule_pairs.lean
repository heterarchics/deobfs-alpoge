module

public import Proofs.read_join_decomposition

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
open matroid_structure_entropy_decomposition_determinant_2.Sub relation_data_indexed_norm_entropy_fiber

variable {C R : Type} {r r' : finite_gen_and_algebraic_trivial C R} {ρ : relation_data_indexed_norm_entropy_fiber r} {ρ' : relation_data_indexed_norm_entropy_fiber r'} {k₀ : Tag R}
  {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def equiv_valuation_padic_valuation_properties (k₀ : Tag R) (W : algebraic_cocycle_data ρ.M A B) (W' : algebraic_cocycle_data ρ'.M A' B') (ι : Type) [Fintype ι] (S : W.N.Sub ι)
    (S' : W'.N.Sub ι) : Prop :=
  ∃ X X', relation_structure ρ ρ' (fun _ : Unit => k₀) ι X X' ∧ (pow ι B ≤ X ∧ X ≤ pow ι A ∧ W.read ι X = S) ∧
    (pow ι B' ≤ X' ∧ X' ≤ pow ι A' ∧ W'.read ι X' = S')

theorem low_eq_K (ρ : relation_data_indexed_norm_entropy_fiber r) (k₀ : Tag R) : ρ.low (fun _ : Unit => k₀) = ρ.K k₀ :=
  le_antisymm (low_le_K ρ (fun _ : Unit => k₀) ()) (Finset.le_inf fun _ _ => le_rfl)

variable {W : algebraic_cocycle_data ρ.M A B} {W' : algebraic_cocycle_data ρ'.M A' B'}

namespace equiv_valuation_padic_valuation_properties

theorem sub_equiv_card (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
      r'.N b a m = r.N b a m) {S S' T T'} (h : equiv_valuation_padic_valuation_properties k₀ W W' ι S S') (h₀ : equiv_valuation_padic_valuation_properties k₀ W W' ι T T') :
    W'.N.rel S' T' = W.N.rel S T := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', witness_7, rfl⟩ := h₀
  rw [W.read_preserves_rel ι _ _ h₁ h₂ h₃ h₄, W'.read_preserves_rel ι _ _ h₁' h₂' h₃' witness_7,
    relation_structure.rel_scaled_via_approx (c := 1) (fun b a m => by rw [hN, one_mul]) hX hY, ENNReal.coe_one, one_mul]

theorem sup_2 {S S' T T'} (h : equiv_valuation_padic_valuation_properties k₀ W W' ι S S') (h₀ : equiv_valuation_padic_valuation_properties k₀ W W' ι T T') : equiv_valuation_padic_valuation_properties k₀ W W' ι (S ⊔ T) (S' ⊔ T') := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', witness_7, rfl⟩ := h₀
  exact ⟨X ⊔ Y, X' ⊔ Y', hX.sup hY, ⟨le_sup_of_le_left h₁, sup_le h₂ h₄, W.h_pow_squeeze ι _ _ h₁ h₂ h₃ h₄⟩,
    le_sup_of_le_left h₁', sup_le h₂' witness_7, W'.h_pow_squeeze ι _ _ h₁' h₂' h₃' witness_7⟩

theorem combine_x {S S' T T'} (h : equiv_valuation_padic_valuation_properties k₀ W W' ι S S') (h₀ : equiv_valuation_padic_valuation_properties k₀ W W' ι T T') : equiv_valuation_padic_valuation_properties k₀ W W' ι (S ⊓ T) (S' ⊓ T') := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', witness_7, rfl⟩ := h₀
  exact ⟨X ⊓ Y, X' ⊓ Y', hX.inf hY, ⟨le_inf h₁ h₃, inf_le_of_left_le h₂, W.read_preserves_meet ι _ _ h₁ h₂ h₃ h₄⟩,
    le_inf h₁' h₃', inf_le_of_left_le h₂', W'.read_preserves_meet ι _ _ h₁' h₂' h₃' witness_7⟩
end equiv_valuation_padic_valuation_properties

structure shift_invariant_data (c₀ : Tag C) (k₀ : Tag R) (A B : ρ.Sub Unit) (A' B' : ρ'.Sub Unit) : Prop where
  hA : A = ρ.U c₀ ⊔ ρ.K k₀
  hB : B = ρ.K k₀
  hA' : A' = ρ'.U c₀ ⊔ ρ'.K k₀
  hB' : B' = ρ'.K k₀
  hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    r'.N b a m = r.N b a m

namespace shift_invariant_data
variable {c₀ : Tag C} (L : shift_invariant_data c₀ k₀ A B A' B')
include L

theorem le : B ≤ A := by rw [L.hA, L.hB]; exact le_sup_right
theorem le' : B' ≤ A' := by rw [L.hA', L.hB']; exact le_sup_right

theorem map (t : Matrix κ ι ℚ) {S S'} (h : equiv_valuation_padic_valuation_properties k₀ W W' ι S S') : equiv_valuation_padic_valuation_properties k₀ W W' κ (S.map t) (S'.map t) := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  have hc := hX.map t
  rw [low_eq_K, low_eq_K, ← L.hB, ← L.hB'] at hc
  exact ⟨_, _, hc, ⟨le_sup_right, sup_le ((sub_map_mono t h₂).trans (sub_pow_map_le t A)) (submodule_unit_pow_mono L.le),
    W.pow_le_bound t X h₁ h₂⟩, le_sup_right, sup_le ((sub_map_mono t h₂').trans (sub_pow_map_le t A')) (submodule_unit_pow_mono L.le'),
    W'.pow_le_bound t X' h₁' h₂'⟩

theorem rel_top_top : equiv_valuation_padic_valuation_properties k₀ W W' Unit ⊤ ⊤ := by
  have hc := relation_structure.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => c₀) (Empty.elim : Empty → _)
    (1 : Matrix Unit Unit ℚ) 0 (1 : Matrix Unit Unit ℚ)
  have e : ∀ {s : finite_gen_and_algebraic_trivial C R} (σ : relation_data_indexed_norm_entropy_fiber s), σ.U ∘ (fun _ : Unit => c₀) = fun _ => σ.U c₀ := fun _ => rfl
  simp only [kernel_empty_eq_top, inf_top_eq, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one, low_eq_K, sub_pow_unit_eq_id, e, id_eq_id_x, identity_matrix_kernel_eq_pow] at hc
  rw [← L.hA, ← L.hA'] at hc
  exact ⟨_, _, hc, ⟨(sub_pow_unit_eq_id B).le.trans L.le, (sub_pow_unit_eq_id A).ge, (congrArg _ (sub_pow_unit_eq_id A).symm).trans (W.read_pow_is_top _)⟩,
    (sub_pow_unit_eq_id B').le.trans L.le', (sub_pow_unit_eq_id A').ge, (congrArg _ (sub_pow_unit_eq_id A').symm).trans (W'.read_pow_is_top _)⟩

theorem app_bot (ι : Type) [Fintype ι] : equiv_valuation_padic_valuation_properties k₀ W W' ι ⊥ ⊥ := by
  have h := L.map (W := W) (W' := W') (0 : Matrix ι Unit ℚ) L.rel_top_top
  have e : ∀ (M : matroid_structure_entropy_decomposition_determinant_2.{0} ℚ), (⊤ : M.Sub Unit).map (0 : Matrix ι Unit ℚ) = ⊥ := fun M =>
    le_bot_iff.1 (submodule_map_le_comap_iff.2 (sub_comap_zero _).ge)
  rwa [e, e] at h

theorem rel_finset_sup_submodule_coupling_relation {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, equiv_valuation_padic_valuation_properties k₀ W W' ι (S j) (S' j)) : equiv_valuation_padic_valuation_properties k₀ W W' ι (s.sup S) (s.sup S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.app_bot ι
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert]; exact (h j).sup_2 ih

theorem sup_map_matrix (q : Matrix μ ι ℚ) {U : ι → W.N.Sub Unit} {U' : ι → W'.N.Sub Unit}
    (h : ∀ i, equiv_valuation_padic_valuation_properties k₀ W W' Unit (U i) (U' i)) : equiv_valuation_padic_valuation_properties k₀ W W' μ (sup_map_matrix q U) (sup_map_matrix q U') :=
  L.rel_finset_sup_submodule_coupling_relation univ fun i => L.map _ (h i)

theorem top (ι : Type) [Fintype ι] : equiv_valuation_padic_valuation_properties k₀ W W' ι ⊤ ⊤ := by
  classical
  have h := L.sup_map_matrix (W := W) (W' := W') (1 : Matrix ι ι ℚ) fun _ => L.rel_top_top
  rwa [id_eq_id_x, id_eq_id_x, identity_matrix_kernel_eq_pow, identity_matrix_kernel_eq_pow, submodule_unit_pow_top, submodule_unit_pow_top] at h

theorem reindex_T (t : Matrix κ ι ℚ) {T T'} (h : equiv_valuation_padic_valuation_properties k₀ W W' κ T T') : equiv_valuation_padic_valuation_properties k₀ W W' ι (T.reindex_T t) (T'.reindex_T t) := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, e⟩, h₁', h₂', e'⟩ := L.top (W := W) (W' := W') ι
  obtain rfl : X = pow ι A := h₂.antisymm (ρ.M.strict (by
    rw [← W.read_preserves_rel ι _ _ (submodule_unit_pow_mono L.le) le_rfl h₁ h₂, e]; exact W.N.rel_eq_zero_of_le_modular_lattice_metric le_top))
  obtain rfl : X' = pow ι A' := h₂'.antisymm (ρ'.M.strict (by
    rw [← W'.read_preserves_rel ι _ _ (submodule_unit_pow_mono L.le') le_rfl h₁' h₂', e']; exact W'.N.rel_eq_zero_of_le_modular_lattice_metric le_top))
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', witness_7, rfl⟩ := h
  exact ⟨_, _, hX.comap t hY,
    ⟨le_inf h₁ (submodule_map_le_comap_iff.1 ((sub_pow_map_le t B).trans h₃)), inf_le_left, W.bound_condition t Y h₃ h₄⟩,
    le_inf h₁' (submodule_map_le_comap_iff.1 ((sub_pow_map_le t B').trans h₃')), inf_le_left, W'.bound_condition t Y' h₃' witness_7⟩

theorem rel_finset_inf {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, equiv_valuation_padic_valuation_properties k₀ W W' ι (S j) (S' j)) : equiv_valuation_padic_valuation_properties k₀ W W' ι (s.inf S) (s.inf S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.top ι
  | insert j s _ ih => rw [Finset.inf_insert, Finset.inf_insert]; exact (h j).combine_x ih

theorem row_at_label (p : Matrix κ μ ℚ) {K : κ → W.N.Sub Unit} {K' : κ → W'.N.Sub Unit}
    (h : ∀ k, equiv_valuation_padic_valuation_properties k₀ W W' Unit (K k) (K' k)) : equiv_valuation_padic_valuation_properties k₀ W W' μ (row_at_label p K) (row_at_label p K') :=
  L.rel_finset_inf univ fun k => L.reindex_T _ (h k)

theorem rel_prod_x {S S' T T'} (hS : equiv_valuation_padic_valuation_properties k₀ W W' ι S S') (hT : equiv_valuation_padic_valuation_properties k₀ W W' κ T T') :
    equiv_valuation_padic_valuation_properties k₀ W W' (ι × κ) (S.rel_prod_x T) (S'.rel_prod_x T') := by
  rw [diag_eq_inf_left_right, diag_eq_inf_left_right]
  exact (L.rel_finset_inf univ fun _ => L.reindex_T _ hS).combine_x (L.rel_finset_inf univ fun _ => L.reindex_T _ hT)

theorem sub_equiv_card {S S'} (h : equiv_valuation_padic_valuation_properties k₀ W W' ι S S') : finite_strict_complete_distance.r_log_bound S = finite_strict_complete_distance.r_log_bound S' := by
  rw [finite_strict_complete_distance.r_log_bound, finite_strict_complete_distance.r_log_bound, h.sub_equiv_card L.hN (L.app_bot ι)]

theorem basic_open_set {𝒰 : Set (W.N.Sub Unit)} {Q : W'.N.Sub Unit → Prop} (ht : Q ⊤) (hb : Q ⊥)
    (h𝒰 : ∀ U ∈ 𝒰, ∃ U', equiv_valuation_padic_valuation_properties k₀ W W' Unit U U' ∧ Q U') {S : W.N.Sub ι} (hS : submodule_generation_predicate 𝒰 ι S) :
    ∃ S', equiv_valuation_padic_valuation_properties k₀ W W' ι S S' ∧ ∃ (κ : Type) (_ : Fintype κ) (U' : κ → W'.N.Sub Unit), (∀ k, Q (U' k)) ∧
      ((∃ q, S' = indexed_norm_entropy_fiber.sup_map_matrix q U') ∨ ∃ p, S' = indexed_norm_entropy_fiber.row_at_label p U') := by
  obtain ⟨κ, _, U, hU, group_convolution_form⟩ := decompose_submodule_as_diag_or_anti_diag hS
  have : ∀ k, ∃ U', equiv_valuation_padic_valuation_properties k₀ W W' Unit (U k) U' ∧ Q U' := fun k => by
    rcases hU k with h | h | h
    · exact h𝒰 _ h
    · exact ⟨⊤, h ▸ L.rel_top_top, ht⟩
    · exact ⟨⊥, h ▸ L.app_bot Unit, hb⟩
  choose U' hU' hQ using this
  rcases group_convolution_form with ⟨q, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨_, L.sup_map_matrix q hU', κ, _, U', hQ, .inl ⟨q, rfl⟩⟩
  · exact ⟨_, L.row_at_label p hU', κ, _, U', hQ, .inr ⟨p, rfl⟩⟩
end shift_invariant_data

theorem bounds_submodule_rank_relation (ρ : relation_data_indexed_norm_entropy_fiber r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ρ.K k₀ ≤ ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b ∧ ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ :=
  ⟨(ρ.is_glb_fiber_count_bounds k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right,
    (ρ.is_glb_fiber_count_bounds k₀ γ c b).1 ⟨0, le_rfl, by rw [zero_mul, sub_zero]⟩⟩

theorem shift_invariant_data.step_indicator_diff_orthogonal_pair_lattice_steps {γ : ℝ → C} {c : ℝ} (L : shift_invariant_data ⟨γ 0, c⟩ k₀ A B A' B') (b : ℝ) :
    equiv_valuation_padic_valuation_properties k₀ W W' Unit (W.read Unit (ρ.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b)) (W'.read Unit (ρ'.step_indicator_diff_orthogonal_pair_lattice_steps k₀ γ c b)) := by
  refine ⟨_, _, ρ.rel_eq_2 ρ' k₀ γ c b, ⟨?_, ?_, rfl⟩, ?_, ?_, rfl⟩ <;> rw [sub_pow_unit_eq_id]
  · rw [L.hB]; exact (bounds_submodule_rank_relation ρ k₀ γ c b).1
  · rw [L.hA]; exact (bounds_submodule_rank_relation ρ k₀ γ c b).2
  · rw [L.hB']; exact (bounds_submodule_rank_relation ρ' k₀ γ c b).1
  · rw [L.hA']; exact (bounds_submodule_rank_relation ρ' k₀ γ c b).2

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
