module

public import Proofs.sigma_pi_type_decomposition

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] (F : Flat)

theorem flat_instance_indexed_norm_entropy_fiber.up_adds_constant (a : flat_instance_indexed_norm_entropy_fiber) (c : ℝ) (x) : (a.up c).step_integral x = a.step_integral x + c := (add_assoc _ _ _).symm

theorem flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.up {a b : flat_instance_indexed_norm_entropy_fiber} (h : a.structure_dominance_transitive_closure b) (c : ℝ) : (a.up c).structure_dominance_transitive_closure (b.up c) :=
  Relation.ReflTransGen.lift (flat_instance_indexed_norm_entropy_fiber.up · c) (fun a b ⟨S, hT, hw⟩ => ⟨S, hT, fun x x' h h' =>
    (a.up_adds_constant c x).trans_le ((add_le_add_left (hw x x' h h') c).trans_eq (b.up_adds_constant c x').symm)⟩) _ _ h

theorem flat_instance_indexed_norm_entropy_fiber.ex_invariant_under_reindex (G : ℝ) (a : flat_instance_indexed_norm_entropy_fiber) (wt : ∀ v, a.X v → ℝ) (kronecker_delta_index : ℝ) (h : ∀ x, (a.flat_set_fields a.y wt kronecker_delta_index).step_integral x = a.step_integral x) :
    (a.flat_set_fields a.y wt kronecker_delta_index).ex F G = a.ex F G :=
  flat_instance_indexed_norm_entropy_fiber.morphism_ex_invariant F G
    (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.entailment_intro id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun _ => by simp; rfl) fun z _ => (h z).le)
    (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.entailment_intro id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun _ => by simp; rfl) fun z _ => (h z).ge)

theorem flat_instance_indexed_norm_entropy_fiber.ex_invariant_under_shift_delta_kernel_encoding (G : ℝ) (a : flat_instance_indexed_norm_entropy_fiber) (c : euclidean_plane) : (a.shift c).ex F G = a.ex F G := by
  by_cases h : a.T = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact (ite_eq_right h).trans ((congrArg (fun r => Real.exp (r / G)) (a.shift_entropy_invariance F h c)).trans
      (ite_eq_right h).symm)

theorem flat_instance_indexed_norm_entropy_fiber.ex_equiv_flat_maps_to {F F' : Flat} (h : flat_equivalence F F') (G : ℝ) (a : flat_instance_indexed_norm_entropy_fiber) : a.ex F' G = a.rmk_dual.ex F G := by
  rw [flat_instance_indexed_norm_entropy_fiber.ex, flat_instance_indexed_norm_entropy_fiber.equivalent_flat_entropy_equality h]
  rfl

theorem flat_instance_indexed_norm_entropy_fiber.ex_zero_when_T_zero (G : ℝ) {a : flat_instance_indexed_norm_entropy_fiber} (h : a.T = 0) : a.ex F G = 0 := ite_eq_left h

def weighted_family.shift (e : weighted_family A) (p : euclidean_plane) : weighted_family A := { e with d := fun l => e.d l + p }

omit [Fintype A] in
theorem weighted_family.Loc.shift {e e' : weighted_family A} (h : e.Loc e') (p : euclidean_plane) : (e.shift p).Loc (e'.shift p) :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, kernel_submonoid_pullback hK (· + p) id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, hw⟩

theorem sum_selection_value (s : ℝ) (t : weighted_family B) (u : weighted_family A) (k : B → A → ℚ) (z) :
    (equivariant_ineq_embedding s t u k).step_integral z = t.step_integral (fun l => z (.inl l)) + u.step_integral fun l => z (.inr l) := weighted_family.mul_expectation t u z

private theorem T_via_shift_mul (s : ℝ) (t : weighted_family B) (u : weighted_family A) (k : B → A → ℚ) (z) :
    (equivariant_ineq_embedding s t u k).T z = (((t.shift !₂[0, s]).mul u).linear_map_preserves_reduction fun _ : Unit => Function.uncurry k).T () z :=
  (Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun _ _ => mul_assoc ..)

theorem preserved_under_loc {s : ℝ} {t t' : weighted_family B} {u u' : weighted_family A} (h : t.Loc t') (h' : u.Loc u') (k : B → A → ℚ) :
    (equivariant_ineq_embedding s t u k).field_lifting_and_implicit_function (equivariant_ineq_embedding s t' u' k) := by
  obtain ⟨K, hK, hT, hw⟩ := ((h.shift !₂[0, s]).mul h').linear_map_preserves_reduction fun _ : Unit => Function.uncurry k
  exact flat_instance_indexed_norm_entropy_fiber.kernel_induced_morphism hK (fun x => (T_via_shift_mul s t u k x).trans ((hT () x).trans
    (sum_congr rfl fun x' _ => congrArg _ (T_via_shift_mul s t' u' k x').symm)))
    fun x x' h₀ => hw () x x' ((T_via_shift_mul s t' u' k x').symm.trans_ne h₀)

theorem preserved_under_inputs {s : ℝ} {t t' : weighted_family B} {u u' : weighted_family A} (h : t.structure_dominance_transitive_closure t') (h' : u.structure_dominance_transitive_closure u') (k : B → A → ℚ) :
    (equivariant_ineq_embedding s t u k).structure_dominance_transitive_closure (equivariant_ineq_embedding s t' u' k) :=
  flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.trans (Relation.ReflTransGen.lift (equivariant_ineq_embedding s · u k)
      (fun _ _ h => preserved_under_loc (weighted_family.iff_degree_and_Loc.1 h).2 (weighted_family.Loc.Le_refl u) k) _ _ h)
    (Relation.ReflTransGen.lift (equivariant_ineq_embedding s t' · k)
      (fun _ _ h => preserved_under_loc (weighted_family.Loc.Le_refl t') (weighted_family.iff_degree_and_Loc.1 h).2 k) _ _ h')

theorem invariant_under_pullback (s : ℝ) (t : weighted_family B) (u : weighted_family A) (φ : B' → B) (ψ : A' → A) {k' : B' → A' → ℚ} {k : B → A → ℚ}
    (h : ∀ f : B → A → ℚ, ∑ β, ∑ α, k' β α * f (φ β) (ψ α) = ∑ β, ∑ α, k β α * f β α) :
    equivariant_ineq_embedding s (t.reindex_T φ) (u.reindex_T ψ) k' = equivariant_ineq_embedding s t u k := by
  refine congrArg (equivariant_ineq_embedding s t u k).flat_set_T (funext fun z => ?_)
  simp only [mul_assoc]
  exact h fun β α => t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)

theorem degenerate_kernel (s : ℝ) (t : weighted_family B) (u : weighted_family A) (k : B → A → ℚ) :
    equivariant_ineq_embedding s t u k = equivariant_ineq_embedding s t (u.linear_map_preserves_reduction k) fun β β' => alg_hom_eval (β = β') := by
  refine congrArg (equivariant_ineq_embedding s t u k).flat_set_T (funext fun z => sum_congr rfl fun β _ => ?_)
  refine Eq.trans ?_ ((sum_congr rfl fun _ _ => mul_assoc ..).trans (sum_indicator_eq_at_symm_indexed_norm_entropy_fiber β _)).symm
  exact ((mul_sum ..).trans (sum_congr rfl fun _ _ => (mul_left_comm ..).trans (mul_assoc ..).symm)).symm

theorem via_loc_of {s : ℝ} (t : weighted_family B) {u : weighted_family A} {u' : weighted_family A'} {k : B → A → ℚ} {k' : B → A' → ℚ}
    (h : (u.linear_map_preserves_reduction k).Loc (u'.linear_map_preserves_reduction k')) : (equivariant_ineq_embedding s t u k).field_lifting_and_implicit_function (equivariant_ineq_embedding s t u' k') := by
  rw [degenerate_kernel s t u, degenerate_kernel s t u']
  exact preserved_under_loc (weighted_family.Loc.Le_refl t) h _

theorem up_additive_indexed_norm_entropy_fiber (s : ℝ) (t : weighted_family B) (u : weighted_family A) (k : B → A → ℚ) (c c' : ℝ) :
    equivariant_ineq_embedding s (t.up c) (u.up c') k = (equivariant_ineq_embedding s t u k).up (c + c') :=
  congrArg ((equivariant_ineq_embedding s t u k).flat_set_fields (equivariant_ineq_embedding s t u k).y (equivariant_ineq_embedding s t u k).wt) (add_add_add_comm ..)

theorem scalar_mul_indexed_norm_entropy_fiber (s : ℝ) (t : weighted_family B) (u : weighted_family A) (c : ℚ) (k : B → A → ℚ) :
    (equivariant_ineq_embedding s t u fun β α => c * k β α).structure_dominance_transitive_closure (equivariant_ineq_embedding s t u k) := by
  refine (via_loc_of t (weighted_family.Loc.Loc_criterion_via_factorization (e := u.linear_map_preserves_reduction fun β α => c * k β α) (e' := u.linear_map_preserves_reduction k) id
    (fun l _ _ h => h l rfl) (fun _ => c) (constant_mem_kernel_submonoid c) (fun β x => ?_) fun _ _ _ => le_rfl)).mapped_sub
  exact (sum_congr rfl fun _ _ => mul_assoc ..).trans (mul_sum univ (fun α => k β α * u.T α x) c).symm

private theorem shift_swap (s : ℝ) (t : weighted_family B) (u : weighted_family A) (k : B → A → ℚ) (p q : euclidean_plane)
    (h : !₂[0, s] + p = q) (h' : p = !₂[0, -s] + q) :
    ((equivariant_ineq_embedding s t u k).shift p).structure_dominance_transitive_closure ((equivariant_ineq_embedding (-s) u t fun α β => k β α).shift q) := by
  refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.entailment_intro Sum.swap ?_ (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_) fun z _ => ?_
  · rintro (l | l)
    · exact (add_assoc ..).trans (congrArg _ h'.symm)
    · exact ((add_assoc ..).trans (congrArg _ h)).symm
  · rw [prod_const_one, one_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm ..)
  · refine ((sum_selection_value s t u k z).trans (Eq.symm ((sum_selection_value (-s) u t (fun α β => k β α) _).trans ?_))).le
    exact add_comm _ _

theorem ex_symmetry_negation (G s : ℝ) (t : weighted_family B) (u : weighted_family A) (k : B → A → ℚ) :
    (equivariant_ineq_embedding s t u k).ex F G = (equivariant_ineq_embedding (-s) u t fun α β => k β α).ex F G := by
  have h : (!₂[0, s] : euclidean_plane) + 0 = !₂[0, s] := add_zero _
  have h' : (0 : euclidean_plane) = !₂[0, -s] + !₂[0, s] := by
    ext i
    fin_cases i <;> simp
  have h₂ := shift_swap (-s) u t (fun α β => k β α) _ _ h'.symm (by rw [neg_neg, h])
  rw [neg_neg] at h₂
  rw [← flat_instance_indexed_norm_entropy_fiber.ex_invariant_under_shift_delta_kernel_encoding F G _ 0, flat_instance_indexed_norm_entropy_fiber.morphism_ex_invariant F G (shift_swap s t u k _ _ h h') h₂, flat_instance_indexed_norm_entropy_fiber.ex_invariant_under_shift_delta_kernel_encoding]

theorem negation_identity_indexed_norm_entropy_fiber (s : ℝ) (t : weighted_family B) (u : weighted_family A) (k : B → A → ℚ) :
    (equivariant_ineq_embedding s t u k).rmk_dual = equivariant_ineq_embedding (-s) t.rmk_dual u.rmk_dual k := by
  refine congrArg (fun y => (equivariant_ineq_embedding s t u k).flat_set_fields y (equivariant_ineq_embedding s t u k).wt (equivariant_ineq_embedding s t u k).kronecker_delta_index) (funext ?_)
  rintro (l | l)
  · change negate_second_coord (t.d l + !₂[0, s]) = negate_second_coord (t.d l) + !₂[0, -s]
    ext i
    fin_cases i <;> simp [negate_second_coord, add_comm]
  · rfl

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
