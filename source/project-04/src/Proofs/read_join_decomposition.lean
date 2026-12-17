module

public import Proofs.matrix_image_kernel_bounds
public import Proofs.lattice_hom_norm_duality

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
open matroid_structure_entropy_decomposition_determinant_2.Sub

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

section quadratic_form_main_multivariable_approximation
variable {M : strict_complete_distance.{0} ℚ} {A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} (W : algebraic_cocycle_data M A B) (hBA : B ≤ A)
include hBA

theorem read_rel_to_real {S : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub μ} (hB : pow μ B ≤ S) (hA : S ≤ pow μ A) :
    finite_strict_complete_distance.log_cubed_bound (W.read μ S) = (M.rel S (pow μ B)).toReal := by
  rw [finite_strict_complete_distance.log_cubed_bound, ← W.read_pow_eq_bot, W.read_preserves_rel μ S _ hB hA le_rfl (submodule_unit_pow_mono hBA)]

theorem read_join_decomposition (v : μ → ℚ) {U : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} (hU : U ≤ A) :
    W.read μ (mod_index v U ⊔ pow μ B) = mod_index v (W.read Unit (U ⊔ B)) := by
  have h := W.pow_le_bound (fun i (_ : Unit) => v i) (U ⊔ B) ((sub_pow_unit_eq_id B).le.trans le_sup_right)
    ((sup_le hU hBA).trans (sub_pow_unit_eq_id A).ge)
  have e : mod_index v (U ⊔ B) ⊔ pow μ B = mod_index v U ⊔ pow μ B := by
    rw [vector_image_sup, sup_assoc, sup_eq_right.2 (valuation_le_pow_mixed_sub_approximation_convergence v B)]
  exact (congrArg _ e.symm).trans h

theorem read_matrix_join_decomposition (q : Matrix μ ι ℚ) {U : ι → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} (hU : ∀ i, U i ≤ A) :
    W.read μ (sup_map_matrix q U ⊔ pow μ B) = sup_map_matrix q fun i => W.read Unit (U i ⊔ B) := by
  classical
  have hle : ∀ i, mod_index (fun m => q m i) (U i) ≤ pow μ A := fun i => (valuation_le_pow_mixed_sub_approximation_convergence _ _).trans (submodule_unit_pow_mono (hU i))
  unfold sup_map_matrix
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa using W.read_pow_eq_bot μ
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, sup_sup_distrib_right, W.h_pow_squeeze μ _ _ le_sup_right
      (sup_le (hle i) (submodule_unit_pow_mono hBA)) le_sup_right (sup_le (Finset.sup_le fun j _ => hle j) (submodule_unit_pow_mono hBA)), ih,
      read_join_decomposition W hBA _ (hU i)]

theorem read_meet_decomposition (p : Matrix κ μ ℚ) {K : κ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} (hB : ∀ k, B ≤ K k) (hA : ∀ k, K k ≤ A) :
    W.read μ (pow μ A ⊓ prodLift_x p K) = prodLift_x p fun k => W.read Unit (K k) := by
  classical
  have hle : ∀ k, pow μ B ≤ (K k).reindex_T fun _ m => p k m := fun k =>
    submodule_map_le_comap_iff.1 ((sub_pow_map_le _ B).trans ((sub_pow_unit_eq_id B).le.trans (hB k)))
  unfold prodLift_x
  induction (univ : Finset κ) using Finset.induction_on with
  | empty => simpa using W.read_pow_is_top μ
  | insert k s hk ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_inf_distrib_left, W.read_preserves_meet μ _ _
      (le_inf (submodule_unit_pow_mono hBA) (hle k)) inf_le_left (le_inf (submodule_unit_pow_mono hBA) (Finset.le_inf fun j _ => hle j))
      inf_le_left, ih]
    exact congrArg (· ⊓ _) (W.bound_condition _ _ ((sub_pow_unit_eq_id B).le.trans (hB k)) ((hA k).trans (sub_pow_unit_eq_id A).ge))
end quadratic_form_main_multivariable_approximation

def tag_of {C ι : Type} (h : ℝ) (a : ι → C) : ι → Tag C := fun i => ⟨a i, h⟩

section section_name_51
variable {C R : Type} {r : finite_gen_and_algebraic_trivial C R} (ρ : relation_data_indexed_norm_entropy_fiber r) {c₀ : C} {r₀ : R}

theorem r_reflexive_submodule_rank_relation_2 (u : C) : r.rmk_monotone_in_element u u := fun _ _ _ _ => le_rfl
theorem r_reflexive_submodule_rank_relation_3 (τ : R) : r.monotone_in_tau τ τ := fun _ _ _ _ => le_rfl

theorem rel_equals_N_submodule_rank_relation_2 [DecidableEq μ] (a : ι → Tag C) (k₀ : Tag R) (q : Matrix μ ι ℚ) :
    ρ.M.rel (sup_map_matrix q (ρ.U ∘ a)) (pow μ (ρ.K k₀)) = r.N (fun _ => k₀) a q := by
  have h := ρ.rel_eq a (fun _ : μ => k₀) 1 q
  rwa [Matrix.one_mul, show ρ.K ∘ (fun _ : μ => k₀) = fun _ => ρ.K k₀ from rfl, identity_matrix_kernel_eq_pow] at h

theorem tag_upper_bound_by_high (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a := Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)

theorem low_le_K (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) := Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem u_bound_by_c0_or_k0 {u : C} (h : r.rmk_monotone_in_element u c₀) (c : ℝ) (k₀ : Tag R) : ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.U_monotone_in_u h c fun _ : Unit => k₀).trans (sup_le_sup_left (low_le_K ρ (fun _ : Unit => k₀) ()) _)

theorem high_membership_from_matrix (a : ι → Tag C) (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ) (k : κ) {x}
    (hx : x ∈ (sup_map_matrix q (ρ.U ∘ a)).1) : (fun _ => base_tag_true _ p x k) ∈ (ρ.high a).1 :=
  mem_sub_pow.1 (sub_pow_map_le p _ ⟨x, matrix_valuation_le_pow q (tag_upper_bound_by_high ρ a) hx, rfl⟩) k

variable {a : ι → C} {b : κ → R} (ha : ∀ i, r.rmk_monotone_in_element (a i) c₀) (hb : ∀ k, r.monotone_in_tau (b k) r₀)
  (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ)

include hb in
theorem inf_le_transformed_matrix :
    sup_map_matrix q (ρ.U ∘ tag_of 0 a) ⊓ pow μ (ρ.K ⟨r₀, 0⟩) ≤ prodLift_x p (ρ.K ∘ tag_of 0 b) := fun x hx =>
  mem_kernel_matrix_iff.2 fun k => ρ.K_monotone_in_t (hb k) 0 (tag_of 0 a)
    ⟨mem_sub_pow.1 (sub_pow_map_le p _ ⟨x, hx.2, rfl⟩) k, high_membership_from_matrix ρ _ q p k hx.1⟩

include hb in
theorem norm_rel_decomposition [DecidableEq μ] :
    r.N (tag_of 0 b) (tag_of 0 a) (p * q) +
      ρ.M.rel (sup_map_matrix q (ρ.U ∘ tag_of 0 a) ⊓ prodLift_x p (ρ.K ∘ tag_of 0 b)) (pow μ (ρ.K ⟨r₀, 0⟩)) =
      r.N (tag_of 0 fun _ => r₀) (tag_of 0 a) q := by
  have h₀ := inf_le_transformed_matrix ρ (a := a) hb q p
  rw [← ρ.rel_eq, show tag_of 0 (fun _ : μ => r₀) = fun _ => ⟨r₀, 0⟩ from rfl, ← rel_equals_N_submodule_rank_relation_2 ρ,
    ← ρ.M.rel_inf_eq_rel (sup_map_matrix q _) (pow μ _), ρ.M.rel_add (le_inf inf_le_left h₀) inf_le_left, ρ.M.rel_inf_eq_rel]
  congr 1
  refine ρ.M.rel_eq_of_inf_eq (le_antisymm ?_ (inf_le_inf_left _ inf_le_right))
  exact le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right)

include ha hb in
theorem meet_join_distributivity :
    (sup_map_matrix q (ρ.U ∘ tag_of 0 a) ⊔ pow μ (ρ.K ⟨r₀, 0⟩)) ⊓ prodLift_x p (fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) =
      sup_map_matrix q (ρ.U ∘ tag_of 0 a) ⊓ prodLift_x p (ρ.K ∘ tag_of 0 b) ⊔ pow μ (ρ.K ⟨r₀, 0⟩) := by
  have hK : pow μ (ρ.K ⟨r₀, 0⟩) ≤ prodLift_x p fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun x hx =>
    mem_kernel_matrix_iff.2 fun k => (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ _) (mem_sub_pow.1 (sub_pow_map_le p _ ⟨x, hx, rfl⟩) k)
  rw [sup_comm, sup_inf_assoc_of_le _ hK, sup_comm]
  congr 1
  refine sub_ext_iff_mem fun x => and_congr_right fun hx => mem_kernel_matrix_iff.trans (Iff.trans (forall_congr' fun k => ?_) mem_kernel_matrix_iff.symm)
  have hy := high_membership_from_matrix ρ _ q p k hx
  revert hy
  generalize (fun _ : Unit => base_tag_true _ p x k) = y
  intro hy
  constructor
  · intro h
    obtain ⟨u, hu, z, hz, rfl⟩ := submodule_sup_mem_iff.1 h
    refine (ρ.K ⟨b k, 0⟩).1.add_mem hu.2
      (ρ.K_monotone_in_t (hb k) 0 (fun o : Option ι => o.elim ⟨c₀, 0⟩ (tag_of 0 a)) ⟨hz, ?_⟩)
    have h₁ : ρ.high (tag_of 0 a) ≤ ρ.high fun o : Option ι => o.elim ⟨c₀, 0⟩ (tag_of 0 a) :=
      Finset.sup_le fun i _ => tag_upper_bound_by_high ρ (fun o : Option ι => o.elim ⟨c₀, 0⟩ (tag_of 0 a)) (some i)
    have h₂ := tag_upper_bound_by_high ρ (fun o : Option ι => o.elim ⟨c₀, 0⟩ (tag_of 0 a)) none hu.1
    simpa using Submodule.sub_mem _ (h₁ hy) h₂
  · intro h
    let β : Bool → Tag R := fun o => if o then ⟨r₀, 0⟩ else ⟨b k, 0⟩
    have h₁ : ρ.high (tag_of 0 a) ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.low β := Finset.sup_le fun i _ => ρ.U_monotone_in_u (ha i) 0 β
    obtain ⟨u, hu, z, hz, rfl⟩ := submodule_sup_mem_iff.1 (h₁ hy)
    refine submodule_sup_mem_iff.2 ⟨u, ⟨hu, ?_⟩, z, low_le_K ρ β true hz, rfl⟩
    simpa using Submodule.sub_mem (ρ.K ⟨b k, 0⟩).1 h (low_le_K ρ β false hz)

abbrev parameter_conditions (c₀ : C) (r₀ : R) := algebraic_cocycle_data ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩)

variable {ρ} (W : parameter_conditions ρ c₀ r₀)

def mapped_sub (u : C) : W.N.Sub Unit := W.read Unit (ρ.U ⟨u, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
def psi_bot_comap (τ : R) : W.N.Sub Unit := W.read Unit (ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)

theorem sub_u_at_c0_is_top : mapped_sub W c₀ = ⊤ := by rw [mapped_sub, ← W.read_pow_is_top Unit, sub_pow_unit_eq_id]

theorem sub_tau_at_r0_is_bot : psi_bot_comap W r₀ = ⊥ := 
  (congrArg _ ((sup_eq_right.2 inf_le_right).trans (sub_pow_unit_eq_id _).symm)).trans (W.read_pow_eq_bot Unit)

include ha hb in
theorem cardinality_norm_difference :
    finite_strict_complete_distance.log_cubed_bound (M := W.N) (sup_map_matrix q (fun i => mapped_sub W (a i)) ⊓ prodLift_x p fun k => psi_bot_comap W (b k)) =
      r.N (tag_of 0 fun _ => r₀) (tag_of 0 a) q - r.N (tag_of 0 b) (tag_of 0 a) (p * q) := by
  classical
  have hU : ∀ i, (ρ.U ∘ tag_of 0 a) i ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun i => u_bound_by_c0_or_k0 ρ (ha i) 0 _
  have hX := sup_le (matrix_valuation_le_pow q hU) (submodule_unit_pow_mono le_sup_right)
  have hK : pow μ (ρ.K ⟨r₀, 0⟩) ≤ prodLift_x p fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun x hx =>
    mem_kernel_matrix_iff.2 fun k => (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ _) (mem_sub_pow.1 (sub_pow_map_le p _ ⟨x, hx, rfl⟩) k)
  have h₁ := read_matrix_join_decomposition W le_sup_right q hU
  have h₂ := read_meet_decomposition W le_sup_right p (K := fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
    (fun _ => le_sup_right) fun _ => sup_le_sup_right inf_le_left _
  have h₃ := norm_rel_decomposition ρ (a := a) hb q p
  unfold mapped_sub psi_bot_comap
  erw [← h₁]
  rw [← h₂, ← W.read_preserves_meet μ _ _ le_sup_right hX (le_inf (submodule_unit_pow_mono le_sup_right) hK) inf_le_left, ← inf_assoc,
    inf_eq_left.2 hX, meet_join_distributivity ρ ha hb, read_rel_to_real W le_sup_right le_sup_right
      ((sup_le_sup_right inf_le_left _).trans hX), ρ.M.rel_sup_right, eq_sub_iff_add_eq']
  have hfin := (ENNReal.add_ne_top.1 (h₃.trans_ne ENNReal.coe_ne_top)).2
  rw [← ENNReal.coe_toReal, ← ENNReal.coe_toReal, ← h₃, ENNReal.toReal_add ENNReal.coe_ne_top hfin]

include ha in
theorem cardinality_q_transform : finite_strict_complete_distance.log_cubed_bound (M := W.N) (sup_map_matrix q fun i => mapped_sub W (a i)) = r.N (tag_of 0 fun _ => r₀) (tag_of 0 a) q := by
  have h := cardinality_norm_difference (b := (Empty.elim : Empty → R)) ha (fun k => k.elim) q 0 W
  rwa [kernel_empty_eq_top, inf_top_eq, Matrix.zero_mul, r.zero, NNReal.coe_zero, sub_zero] at h

include hb in
theorem cardinality_p_transform [DecidableEq μ] : finite_strict_complete_distance.log_cubed_bound (M := W.N) (prodLift_x p fun k => psi_bot_comap W (b k)) =
    r.N (tag_of 0 fun _ => r₀) (tag_of 0 fun _ => c₀) (1 : Matrix μ μ ℚ) - r.N (tag_of 0 b) (tag_of 0 fun _ => c₀) p := by
  have h := cardinality_norm_difference (a := fun _ : μ => c₀) (fun _ => r_reflexive_submodule_rank_relation_2 c₀) hb 1 p W
  rwa [sub_u_at_c0_is_top, id_eq_id_x, identity_matrix_kernel_eq_pow, submodule_unit_pow_top, top_inf_eq, Matrix.mul_one] at h
end section_name_51

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_rank_relation
