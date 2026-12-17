module
public import Proofs.height_bound_conjecture_2
public import Proofs.algebraic_adjoin_differentials

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.combined_six_hypotheses_bundle
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_system bounded_height_framework.V.height_bound_system.local_approximation elimination_height_bounds MvPolynomial

namespace system_height_transfer

theorem iterate_monotone_bound_lead_degree_growth_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b k : ℕ) : G b ≤ G^[k + 1] b := by
  have hb : b ≤ G b := (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hG.1 (hb.trans ih)

theorem lift_growth_lower_bound_lead_degree_growth_bounds {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) : (g + 2) ^ (g + 2) ≤ G' g :=
  (h.1.2 g).trans ((iterate_monotone_bound_lead_degree_growth_bounds h.1 g 98).trans (h.2 g))

theorem elementary_inequality_power (g : ℕ) : g + g * g ≤ (g + 2) ^ (g + 2) ∧ 2 ^ g ≤ (g + 2) ^ (g + 2) := by
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨le_trans (by nlinarith) h2, ?_⟩
  calc 2 ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

variable {S : System} {lead : S.B → S.σ}

theorem lead_degree_bound (D : ℕ) (α : S.σ →₀ ℕ) :
    (complement_degree S lead D α).degree ≤ Fintype.card S.σ * D := by
  rw [complement_degree, map_sum]
  simp only [Finsupp.degree_single]
  calc ∑ b ∈ lead_index_set S, (D - Finsupp.weight (weight_vector_algebraic_adjoin_weighted S) α b) ≤ ∑ _b ∈ lead_index_set S, D :=
        Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    _ = (lead_index_set S).card * D := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Fintype.card S.σ * D := by
        refine Nat.mul_le_mul_right _ ?_
        exact (Finset.card_image_le).trans (by rw [Finset.card_univ])

theorem total_degree_bound_lead (p : MvPolynomial S.σ ℤ) :
    (weighted_homogenize S lead p).totalDegree ≤ p.totalDegree + Fintype.card S.σ * p.totalDegree := by
  rw [weighted_homogenize]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  change (α + complement_degree S lead p.totalDegree α).degree ≤ _
  rw [map_add]
  exact Nat.add_le_add (le_totalDegree hα) (lead_degree_bound _ α)

theorem lead_coeff_natAbs_bounded_by_sum_coeff_natAbs (p : MvPolynomial S.σ ℤ) (γ : S.σ →₀ ℕ) :
    ((weighted_homogenize S lead p).coeff γ).natAbs ≤ ∑ α ∈ p.support, (p.coeff α).natAbs := by
  rw [weighted_homogenize, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [coeff_monomial]
  split_ifs <;> simp

theorem sum_natAbs_coeff_invariant_under_rename {ι τ : Type} [DecidableEq τ] {f : ι → τ} (hf : Function.Injective f)
    (H : MvPolynomial ι ℤ) :
    ∑ α ∈ (rename f H).support, ((rename f H).coeff α).natAbs = ∑ α ∈ H.support, (H.coeff α).natAbs := by
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_rename_mapDomain f hf]

def section_variable_assignment (S : System) (lead : S.B → S.σ) : S.σ → MvPolynomial (S.independent_pair_structure lead) ℤ :=
  fun s => if h : lead (S.β (.inl s)) ≠ s then X ⟨s, h⟩ else 1

theorem aeval_dehomogenize_homogeneous (hl : S.lead_is_section lead) (H : MvPolynomial (S.independent_pair_structure lead) ℤ) :
    aeval (section_variable_assignment S lead) (weighted_homogenize S lead (rename Subtype.val H)) = H := by
  erw [aeval_homogenize_preserved (lead := lead)]
  · rw [aeval_rename]
    conv_rhs => rw [← aeval_X_left_apply H]
    congr 2
    funext t
    simp [section_variable_assignment, t.2]
  · intro s
    simp [section_variable_assignment, hl s]

end system_height_transfer

open system_height_transfer in
theorem implication_chain_step_four : implication_chain_step_4 := by
  intro G G' hGG' S lead g hl hg F _ x hx ⟨H, h_alg_indep_apply, h_second_component_17, h_remaining_19⟩
  have house_pow_le_pow_house := lift_growth_lower_bound_lead_degree_growth_bounds hGG' g
  have h_j_bound_2 := elementary_inequality_power g
  refine ⟨weighted_homogenize S lead (rename Subtype.val H), ?_, ⟨⟨_, homogenized_is_weighted_homogeneous hl _⟩, ?_, ?_⟩, ?_⟩
  · intro h0
    apply h_alg_indep_apply
    rw [← aeval_dehomogenize_homogeneous hl H, h0, map_zero]
  · refine (total_degree_bound_lead _).trans ?_
    have hd : (rename Subtype.val H).totalDegree ≤ g := (totalDegree_rename_le _ _).trans h_second_component_17.1
    calc (rename Subtype.val H).totalDegree + Fintype.card S.σ * (rename Subtype.val H).totalDegree
        ≤ g + g * g := Nat.add_le_add hd (Nat.mul_le_mul hg hd)
      _ ≤ G' g := h_j_bound_2.1.trans house_pow_le_pow_house
  · intro γ
    refine (lead_coeff_natAbs_bounded_by_sum_coeff_natAbs _ γ).trans ?_
    rw [sum_natAbs_coeff_invariant_under_rename Subtype.val_injective]
    exact h_second_component_17.2.trans (h_j_bound_2.2.trans house_pow_le_pow_house)
  · rw [aeval_homogenize_preserved (lead := lead) _ (fun s => hx.2 s), aeval_rename]
    exact h_remaining_19

end bounded_height_framework.V.algebraic_independence_bounding.combined_six_hypotheses_bundle
