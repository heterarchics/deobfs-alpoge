module
public import Proofs.basis_repr_zmod_quotient
public import Proofs.independent_family_construction_2
public import Proofs.modular_decomposition_sieve
public import Proofs.fiber_cardinality_sieve
public import Proofs.backward_recurrence

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant probabilistic_independence_bounds

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace basis_repr_measure

theorem basis_repr_ring_hom_map {m q : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (x : vec_mod_q D q) :
    ρ (lift_vec_to_O b x) = ∑ j, ρ (b j) * (((x j).val : ℤ) : ZMod m) := by
  unfold lift_vec_to_O
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

theorem basis_repr_rounding {q : ℕ} (b : Module.Basis D ℤ O) (x : vec_mod_q D q) (j : D) :
    b.repr (lift_vec_to_O b x) j = ((x j).val : ℤ) := by
  unfold lift_vec_to_O
  rw [Module.Basis.repr_sum_self]

theorem scaled_basis_repr_coord {q q' : ℕ} (b : Module.Basis D ℤ O) (x : vec_mod_q D q) (y : vec_mod_q D q') (v : ℕ) (j : D) :
    add_basis_repr_to_zmod b x (-(v : ℤ) • lift_vec_to_O b y) j = x j + ((-(v : ℤ) * ((y j).val : ℤ) : ℤ) : ZMod q) := by
  show x j + ((b.repr (-(v : ℤ) • lift_vec_to_O b y) j : ℤ) : ZMod q) = _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, basis_repr_rounding]

theorem loc_equiv_measure_preservation {Γ : Type} (g : equiv_relabeling_as_monodromy_matrix) {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (P : Γ → Prop) :
    probability_x (fun ω => P (loc_action g Z ω)) = probability_x (fun ω => P (Z ω)) :=
  prob_action_invariant g (one_point_weighted_sum_probabilistic_independence_bounds.comp P)

theorem basis_unit_sum_eq_one {m : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) :
    ∑ j, ρ (b j) * ((b.repr (1 : O) j : ℤ) : ZMod m) = 1 := by
  have h := congrArg ρ (b.sum_repr (1 : O))
  rw [map_sum, map_one ρ] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

def pairwise_basis_sum_hom {m : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) : (D → ZMod m × ZMod m) →+ ZMod m × ZMod m where
  toFun x := (∑ j, ρ (b j) * (x j).1, ∑ j, ρ (b j) * (x j).2)
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add, Finset.sum_add_distrib, Prod.mk_add_mk]

theorem pairwise_basis_sum_hom_surjective {m : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) :
    Function.Surjective (pairwise_basis_sum_hom b ρ) := by
  intro a
  refine ⟨fun j => (a.1 * ((b.repr (1 : O) j : ℤ) : ZMod m), a.2 * ((b.repr (1 : O) j : ℤ) : ZMod m)), ?_⟩
  have key : ∀ t : ZMod m, ∑ j, ρ (b j) * (t * ((b.repr (1 : O) j : ℤ) : ZMod m)) = t := by
    intro t
    rw [show ∑ j, ρ (b j) * (t * ((b.repr (1 : O) j : ℤ) : ZMod m)) =
        t * ∑ j, ρ (b j) * ((b.repr (1 : O) j : ℤ) : ZMod m) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring, basis_unit_sum_eq_one, mul_one]
  exact Prod.ext (key a.1) (key a.2)

end basis_repr_measure

open basis_repr_measure

theorem decomposition_independence_bound (b : Module.Basis D ℤ O) [Nonempty D] {q power_product_matrix k q₀ q' : ℕ} [NeZero q] [NeZero q₀]
    [NeZero q'] (hb : 2 ≤ power_product_matrix) (hbq : power_product_matrix ^ 4 ≤ q) (hq₀ : q₀ = Nat.sqrt q * power_product_matrix) (hq' : q' = q / Nat.sqrt q)
    {L : product_finite_type → vec_mod_q D q} (hL : uniform_random_variable L) :
    ∃ (X : product_finite_type → vec_mod_q D q₀) (Y : product_finite_type → vec_mod_q D q'), uniform_random_variable (shifted_pair X Y) ∧
      ∀ (m : ℕ) [NeZero m], m ≤ power_product_matrix → ∀ ρ : O →+* ZMod m, ∃ E E₀ : product_finite_type → ZMod m,
        uniform_random_variable (shifted_pair E E₀) ∧ Indep E₀ (shifted_pair L E) ∧
        probability_x (fun ω => E ω ≠ ρ (lift_vec_to_O b (L ω))) ≤ Fintype.card D * (m : ℝ) / q ∧
        probability_x (fun ω => E₀ ω ≠ ρ (lift_vec_to_O b (Y ω))) ≤ 3 * Fintype.card D * (m : ℝ) / power_product_matrix ∧
        ∀ v : ℕ, v ≤ k → probability_x (fun ω => E ω - ((Nat.sqrt q + v : ℕ) : ZMod m) * E₀ ω ≠
          ρ (lift_vec_to_O b (add_basis_repr_to_zmod b (X ω) (-(v : ℤ) • lift_vec_to_O b (Y ω))))) ≤
            Fintype.card D * (6 * (m : ℝ) + 2 * k) / power_product_matrix := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty D›
  have h_lo := (indep_pi_iff (E := fun j ω => L ω j)).1 hL
  obtain ⟨ℓ, h_lift_sum⟩ : ∃ ℓ : product_finite_type → ZMod q, ℓ = fun ω => L ω j₀ := ⟨_, rfl⟩
  have hℓ : uniform_random_variable ℓ := h_lift_sum ▸ h_lo.1 j₀
  obtain ⟨X₁, Y₁, h_elliptic_relation, hE⟩ := modular_decomposition_existence_additive_combinatorics_sieve_2 (k := k) hb hbq hq₀ hq' hℓ
  have h_k_exists_2 := fun i : Fin power_product_matrix => hE (i.val + 1) i.isLt
  choose E E₀ h_eisenstein_data using h_k_exists_2
  have hX₁ : Loc X₁ := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_elliptic_relation).1.1
  have pos_def_preserved : Loc Y₁ := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_elliptic_relation).2.1.1
  have h_applied_2 : ∀ i, Loc (E i) := fun i => (indep_pair_iff_probabilistic_independence_bounds_3.1 (h_eisenstein_data i).1).1.1
  have h_loc_each : ∀ i, Loc (E₀ i) := fun i => (indep_pair_iff_probabilistic_independence_bounds_3.1 (h_eisenstein_data i).1).2.1.1
  have h_covering_prop : Loc (shifted_pair X₁ (shifted_pair Y₁ (fun ω i => shifted_pair (E i) (E₀ i) ω))) :=
    hX₁.shifted_pair (pos_def_preserved.shifted_pair (Loc.iInf_mem_x fun i => (h_eisenstein_data i).1.1))
  obtain ⟨g, h_g_mul_l_mem, squared_polynomial_bound, -⟩ := exists_measurable_extension_independent (L := fun j ω => L ω j) hL (Z := fun _ : product_finite_type => ())
    (modular_update_probability.indep_trivial hL.1) hℓ h_covering_prop
  have h_w_le_truncation : mutually_independent fun j => loc_action (g j) (shifted_pair X₁ (shifted_pair Y₁ (fun ω i => shifted_pair (E i) (E₀ i) ω))) :=
    injective_map_composition squared_polynomial_bound (fun _ => Prod.snd)
  refine ⟨fun ω j => loc_action (g j) X₁ ω, fun ω j => loc_action (g j) Y₁ ω, ?_, ?_⟩
  · have hT : uniform_random_variable fun ω j => shifted_pair (loc_action (g j) X₁) (loc_action (g j) Y₁) ω :=
      indep_pi_iff.2 ⟨fun j => h_elliptic_relation.loc_action (g j), injective_map_composition h_w_le_truncation (fun _ w => (w.1, w.2.1))⟩
    let e : (D → ZMod q₀ × ZMod q') ≃ (D → ZMod q₀) × (D → ZMod q') :=
      { toFun := fun f => (fun j => (f j).1, fun j => (f j).2)
        invFun := fun p j => (p.1 j, p.2 j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact independent_family_measure.indep_equiv_map hT e
  intro m _ hm ρ
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by have := NeZero.pos m; omega⟩
  obtain ⟨hU, hI, h1, h2, h3⟩ := h_eisenstein_data ⟨i, hm⟩
  have h_intro_var_26 : mutually_independent fun j => shifted_pair (loc_action (g j) (E ⟨i, hm⟩)) (loc_action (g j) (E₀ ⟨i, hm⟩)) :=
    injective_map_composition h_w_le_truncation (fun _ w => w.2.2 ⟨i, hm⟩)
  refine ⟨fun ω => ∑ j, ρ (b j) * loc_action (g j) (E ⟨i, hm⟩) ω,
    fun ω => ∑ j, ρ (b j) * loc_action (g j) (E₀ ⟨i, hm⟩) ω, ?_, ?_, ?_, ?_, ?_⟩
  · have hP : uniform_random_variable fun ω j => shifted_pair (loc_action (g j) (E ⟨i, hm⟩)) (loc_action (g j) (E₀ ⟨i, hm⟩)) ω :=
      indep_pi_iff.2 ⟨fun j => hU.loc_action (g j), h_intro_var_26⟩
    exact hP.comp (surjective_add_hom_is_measurable (pairwise_basis_sum_hom b ρ) (pairwise_basis_sum_hom_surjective b ρ))
  · have h_card_bound_22 : ∀ j, Indep (loc_action (g j) (E₀ ⟨i, hm⟩)) (shifted_pair (fun ω => L ω j) (loc_action (g j) (E ⟨i, hm⟩))) := by
      intro j
      have hj : Indep (loc_action (g j) (E₀ ⟨i, hm⟩)) (shifted_pair (loc_action (g j) ℓ) (loc_action (g j) (E ⟨i, hm⟩))) := by
        refine (hI.loc_action (g j)).mono (independent_family_measure.indep_self _) ?_
        intro ω ω' h
        have h' : ((((ℓ ((g j).1.symm ω)).val : ℕ) : ℤ), E ⟨i, hm⟩ ((g j).1.symm ω)) =
            ((((ℓ ((g j).1.symm ω')).val : ℕ) : ℤ), E ⟨i, hm⟩ ((g j).1.symm ω')) := h
        have e1 := congrArg Prod.fst h'
        have e2 := congrArg Prod.snd h'
        simp only at e1 e2
        show (ℓ ((g j).1.symm ω), E ⟨i, hm⟩ ((g j).1.symm ω)) = (ℓ ((g j).1.symm ω'), E ⟨i, hm⟩ ((g j).1.symm ω'))
        rw [ZMod.val_injective _ (by exact_mod_cast e1 : (ℓ ((g j).1.symm ω)).val = (ℓ ((g j).1.symm ω')).val), e2]
      rwa [h_g_mul_l_mem j] at hj
    have hAB : mutually_independent fun j => shifted_pair (loc_action (g j) (E₀ ⟨i, hm⟩)) (shifted_pair (fun ω => L ω j) (loc_action (g j) (E ⟨i, hm⟩))) :=
      injective_map_composition squared_polynomial_bound (fun _ p => ((p.2.2.2 ⟨i, hm⟩).2, (p.1, (p.2.2.2 ⟨i, hm⟩).1)))
    refine (independent_of_pointwise_independent hAB h_card_bound_22).mono ?_ ?_
    · intro ω ω' h
      exact congrArg (fun t : D → ZMod (i + 1) => ∑ j, ρ (b j) * t j) h
    · intro ω ω' h
      exact Prod.ext (funext fun j => congrArg Prod.fst (congrFun h j))
        (congrArg (fun t : D → ZMod q × ZMod (i + 1) => ∑ j, ρ (b j) * (t j).2) h)
  · calc probability_x (fun ω => ∑ j, ρ (b j) * loc_action (g j) (E ⟨i, hm⟩) ω ≠ ρ (lift_vec_to_O b (L ω)))
        ≤ probability_x (fun ω => ∃ j ∈ Finset.univ, loc_action (g j) (E ⟨i, hm⟩) ω ≠
            (((loc_action (g j) ℓ ω).val : ℤ) : ZMod (i + 1))) := by
          refine modular_update_probability.entropy_monotone_in_event fun ω h => ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [basis_repr_ring_hom_map]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hc j (Finset.mem_univ j), congrFun (h_g_mul_l_mem j) ω]
      _ ≤ ∑ j, probability_x (fun ω => loc_action (g j) (E ⟨i, hm⟩) ω ≠ (((loc_action (g j) ℓ ω).val : ℤ) : ZMod (i + 1))) :=
          outer_measure_subadditivity_finite_independence_outer_measure _ _
      _ = ∑ _j : D, probability_x (fun ω => E ⟨i, hm⟩ ω ≠ slice_by_fixed_q (i + 1) (probabilistic_independence_bounds.lift_vec_to_O ℓ) ω) :=
          Finset.sum_congr rfl fun j _ => loc_equiv_measure_preservation (g j) ((h_applied_2 ⟨i, hm⟩).shifted_pair hℓ.1)
            (fun p : ZMod (i + 1) × ZMod q => p.1 ≠ (((p.2.val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, ((i + 1 : ℕ) : ℝ) / q := Finset.sum_le_sum fun _ _ => h1
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · calc probability_x (fun ω => ∑ j, ρ (b j) * loc_action (g j) (E₀ ⟨i, hm⟩) ω ≠ ρ (lift_vec_to_O b (fun j => loc_action (g j) Y₁ ω)))
        ≤ probability_x (fun ω => ∃ j ∈ Finset.univ, loc_action (g j) (E₀ ⟨i, hm⟩) ω ≠
            (((loc_action (g j) Y₁ ω).val : ℤ) : ZMod (i + 1))) := by
          refine modular_update_probability.entropy_monotone_in_event fun ω h => ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [basis_repr_ring_hom_map]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hc j (Finset.mem_univ j)]
      _ ≤ ∑ j, probability_x (fun ω => loc_action (g j) (E₀ ⟨i, hm⟩) ω ≠ (((loc_action (g j) Y₁ ω).val : ℤ) : ZMod (i + 1))) :=
          outer_measure_subadditivity_finite_independence_outer_measure _ _
      _ = ∑ _j : D, probability_x (fun ω => E₀ ⟨i, hm⟩ ω ≠ slice_by_fixed_q (i + 1) (probabilistic_independence_bounds.lift_vec_to_O Y₁) ω) :=
          Finset.sum_congr rfl fun j _ => loc_equiv_measure_preservation (g j) ((h_loc_each ⟨i, hm⟩).shifted_pair pos_def_preserved)
            (fun p : ZMod (i + 1) × ZMod q' => p.1 ≠ (((p.2.val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, 3 * ((i + 1 : ℕ) : ℝ) / power_product_matrix := Finset.sum_le_sum fun _ _ => h2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · intro v boolean_component_weight
    calc probability_x (fun ω => ∑ j, ρ (b j) * loc_action (g j) (E ⟨i, hm⟩) ω -
          ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * ∑ j, ρ (b j) * loc_action (g j) (E₀ ⟨i, hm⟩) ω ≠
          ρ (lift_vec_to_O b (add_basis_repr_to_zmod b (fun j => loc_action (g j) X₁ ω) (-(v : ℤ) • lift_vec_to_O b (fun j => loc_action (g j) Y₁ ω)))))
        ≤ probability_x (fun ω => ∃ j ∈ Finset.univ, loc_action (g j) (E ⟨i, hm⟩) ω -
            ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * loc_action (g j) (E₀ ⟨i, hm⟩) ω ≠
            ((((loc_action (g j) X₁ ω + ((-(v : ℤ) * ((loc_action (g j) Y₁ ω).val : ℤ) : ℤ) : ZMod q₀)).val : ℤ)) :
              ZMod (i + 1))) := by
          refine modular_update_probability.entropy_monotone_in_event fun ω h => ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [basis_repr_ring_hom_map]
          simp only [scaled_basis_repr_coord]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          linear_combination ρ (b j) * hc j (Finset.mem_univ j)
      _ ≤ ∑ j, probability_x (fun ω => loc_action (g j) (E ⟨i, hm⟩) ω -
            ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * loc_action (g j) (E₀ ⟨i, hm⟩) ω ≠
            ((((loc_action (g j) X₁ ω + ((-(v : ℤ) * ((loc_action (g j) Y₁ ω).val : ℤ) : ℤ) : ZMod q₀)).val : ℤ)) :
              ZMod (i + 1))) :=
          outer_measure_subadditivity_finite_independence_outer_measure _ _
      _ = ∑ _j : D, probability_x (fun ω => E ⟨i, hm⟩ ω - ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * E₀ ⟨i, hm⟩ ω ≠
            slice_by_fixed_q (i + 1) (probabilistic_independence_bounds.lift_vec_to_O (shift_label X₁ fun ω' => -(v : ℤ) * probabilistic_independence_bounds.lift_vec_to_O Y₁ ω')) ω) :=
          Finset.sum_congr rfl fun j _ => loc_equiv_measure_preservation (g j) ((h_applied_2 ⟨i, hm⟩).shifted_pair ((h_loc_each ⟨i, hm⟩).shifted_pair (hX₁.shifted_pair pos_def_preserved)))
            (fun p : ZMod (i + 1) × ZMod (i + 1) × ZMod q₀ × ZMod q' => p.1 - ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * p.2.1 ≠
              ((((p.2.2.1 + ((-(v : ℤ) * ((p.2.2.2.val : ℤ)) : ℤ) : ZMod q₀)).val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, (6 * ((i + 1 : ℕ) : ℝ) + 2 * k) / power_product_matrix := Finset.sum_le_sum fun _ _ => h3 v boolean_component_weight
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end additive_combinatorics_sieve.Field
