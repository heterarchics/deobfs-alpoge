import Proofs.algebraicity_extension_transfer
import Proofs.ultrapower_compatible_lift
import Proofs.trans_basis_derivations

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.mv_poly_degree_and_algebraic_closure
open Filter MvPolynomial Set IntermediateField GT

section
variable {k K L ν : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Finite ν] {ξ : ν → K}

theorem fg_top_transitive (top : adjoin k (range ξ) = ⊤) : field_extension_finitely_generated k K := ⟨(finite_range ξ).toFinset, by rw [Finite.coe_toFinset]; exact top⟩

theorem algebraic_extension_from_algebraic_generators {S : Set L} (h : adjoin k S = ⊤) : Algebra.IsAlgebraic (adjoin k S) L :=
  ⟨fun z => isAlgebraic_algebraMap (⟨z, h.ge trivial⟩ : adjoin k S)⟩

theorem equivalence_instance [CharZero k] (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) {η : ν → L} (t : adjoin k (range ξ) = ⊤) (t' : adjoin k (range η) = ⊤)
    (h : ∀ P : MvPolynomial ν k, aeval ξ P = 0 ↔ aeval η P = 0) (g : transcendence_basis_derivation_property k K) : transcendence_basis_derivation_property k L := by
  obtain ⟨j, rfl⟩ := hom t h
  exact sub k k L K j g (fg_top_transitive t') (algebraic_extension_from_algebraic_generators (top_le_iff.1 (t'.ge.trans (adjoin.mono _ _ _ (range_comp_subset_range _ _)))))

omit [Finite ν] in
theorem aeval_adjoin_zero_iff (ξ : ν → K) (P : MvPolynomial ν k) :
    aeval (fun i => (⟨ξ i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (range ξ))) P = 0 ↔ aeval ξ P = 0 :=
  (aeval_zero_preserved_by_alg_hom (adjoin k (range ξ)).val (fun i => ⟨ξ i, subset_adjoin k _ ⟨i, rfl⟩⟩) P).symm

theorem property_iff_under_adjoin [CharZero k] (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (t : adjoin k (range ξ) = ⊤) : transcendence_basis_derivation_property k (adjoin k (range ξ)) ↔ transcendence_basis_derivation_property k K :=
  ⟨equivalence_instance sub (adjoin_range_is_top_algebraic_independence_transfer_4 ξ) t (aeval_adjoin_zero_iff ξ), equivalence_instance sub t (adjoin_range_is_top_algebraic_independence_transfer_4 ξ) fun P => (aeval_adjoin_zero_iff ξ P).symm⟩

def joint_transcendence_witness (S : Set (MvPolynomial ν k)) (g : Prop) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : ν → L), adjoin k (range ξ) = ⊤ ∧ independent_over_k S ξ ∧ (transcendence_basis_derivation_property k L ↔ g)

variable {S : Set (MvPolynomial ν k)} {g g' : Prop}

omit [Finite ν] in
theorem independent_over_k.derivation_matrix_det_formula (h : independent_over_k S ξ) (e : transcendence_basis_derivation_property k (adjoin k (range ξ)) ↔ g) : joint_transcendence_witness S g :=
  ⟨_, _, _, _, adjoin_range_is_top_algebraic_independence_transfer_4 ξ, fun P => (aeval_adjoin_zero_iff ξ P).trans (h P), e⟩

theorem joint_transcendence_witness.floor_div_unique [CharZero k] (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (a : joint_transcendence_witness S g) (b : joint_transcendence_witness S g') : g ↔ g' := by
  obtain ⟨K, _, _, ξ, t, p, e⟩ := a
  obtain ⟨L, _, _, η, t', p', e'⟩ := b
  exact e.symm.trans (Iff.trans ⟨equivalence_instance sub t t' fun P => (p P).trans (p' P).symm, equivalence_instance sub t' t fun P => (p' P).trans (p P).symm⟩ e')

variable [CharZero k] [IsAlgClosed k] (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (down : derivation_approximation_framework.height_property_simplified_transfer) (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) (F : Type) [Field F] [Algebra k F] [IsAlgClosed F]
include sub down to_function

theorem joint_transcendence_witness.ext (a : joint_transcendence_witness S g) : joint_transcendence_witness (MvPolynomial.map (algebraMap k F) '' S) g := by
  obtain ⟨K, _, _, ξ, top, p, e⟩ := a
  obtain ⟨L, _, _, _, _, j, fr⟩ := to_function.2 k K (fg_top_transitive top) F
  have le : adjoin k (range ξ) ≤ ((adjoin F (range (j ∘ ξ))).restrictScalars k).comap j :=
    adjoin_le_iff.2 (range_subset_iff.2 fun i => subset_adjoin F (range (j ∘ ξ)) ⟨i, rfl⟩)
  have t' : adjoin F (range (j ∘ ξ)) = ⊤ := top_le_iff.1 (fr.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun a => le (top.ge trivial))))
  exact ⟨L, _, _, j ∘ ξ, t', p.ext j (to_function.1 k F L K j (fg_top_transitive top) property_transfer_to_module fr).2.1,
    Iff.trans ⟨down k F L K j (fg_top_transitive top) fr, fun g => sub k F L K j g (fg_top_transitive t') (algebraic_extension_from_algebraic_generators fr.1)⟩ e⟩

theorem joint_transcendence_witness.project_2 (a : joint_transcendence_witness (MvPolynomial.map (algebraMap k F) '' S) g) : joint_transcendence_witness S g := by
  obtain ⟨L, _, _, ξ, -, p, -⟩ := id a
  let := ((algebraMap F L).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F L := .of_algebraMap_eq' rfl
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  exact p.project_2.derivation_matrix_det_formula (((p.project_2.derivation_matrix_det_formula Iff.rfl).ext sub down to_function F).floor_div_unique sub a)
end

section
variable {Q k k' ι ν : Type} [Field Q] [CharZero Q] [Field k] [Field k'] [Algebra Q k] [Algebra Q k'] [IsAlgClosed k] [IsAlgClosed k'] [Finite ν]
  {T : Set (MvPolynomial (ι ⊕ ν) Q)} {g : Prop} (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (down : derivation_approximation_framework.height_property_simplified_transfer) (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework)
include sub down to_function

theorem borel_step (φ : k →ₐ[Q] k') (z : ι → k) : joint_transcendence_witness (teichmuller_product (φ ∘ z) '' T) g ↔ joint_transcendence_witness (teichmuller_product z '' T) g := by
  let := (φ : k →+* k').toAlgebra
  have := charZero_of_injective_algebraMap (algebraMap Q k).injective
  have e : teichmuller_product (φ ∘ z) '' T = MvPolynomial.map (algebraMap k k') '' (teichmuller_product z '' T) := by
    rw [image_image]
    exact image_congr fun A _ => (eval_coefficients_map_compat φ z A).symm
  rw [e]
  exact ⟨joint_transcendence_witness.project_2 sub down to_function k', joint_transcendence_witness.ext sub down to_function k'⟩

theorem inv_2 {c : ι → k} {c' : ι → k'} (h : ∀ P : MvPolynomial ι Q, aeval c P = 0 ↔ aeval c' P = 0) (a : joint_transcendence_witness (teichmuller_product c '' T) g) :
    joint_transcendence_witness (teichmuller_product c' '' T) g := by
  obtain ⟨M, _, _, _, z, φ, φ', rfl, rfl⟩ := common_field_factorization h
  exact (borel_step sub down to_function φ' z).2 ((borel_step sub down to_function φ z).1 a)
end

theorem low (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (model : derivation_approximation_framework.existence_of_approximation_data_derivation_approximation_framework) (cert : derivation_approximation_framework.uniform_approximation_bound_derivation_approximation_framework) {k F G E σ κ : Type} [Field k] [CharZero k] [Field F] [CharZero F] [Field G] [Field E]
    {B : ℕ → Type} [∀ n, Field (B n)] {ϖ : (∀ n, B n) →+* G} [∀ n, Algebra k (B n)] [Algebra F E] {π : (ℕ → k) →+* F} (l : structure_good_function π) (l_sq_le_g : structure_good_function ϖ)
    (ρ : E →+* G) (h : ∀ f, ρ (algebraMap F E (π f)) = ϖ fun n => algebraMap k (B n) (f n)) {ξ : ∀ n, σ → B n} [Finite σ] [Fintype κ]
    {y : σ → E} (hy : ∀ i, ρ (y i) = ϖ fun n => ξ n i) (top : ∀ n, adjoin k (range (ξ n)) = ⊤) {e : κ → σ}
    (b : IsTranscendenceBasis F (y ∘ e)) (tb : ∀ᶠ n in hyperfilter ℕ, IsTranscendenceBasis k (ξ n ∘ e)) (g : transcendence_basis_derivation_property F E) :
    ∃ n, transcendence_basis_derivation_property k (B n) := by
  classical
  obtain ⟨D, hD, -⟩ := (lifted_char_poly_eval F E g.1 κ _ b).1
  obtain ⟨M, x, θ, m, N, half_dim_intersection⟩ := model F E g.1 κ _ D hD g
  have this (n) : ∃ D' : κ → Derivation k (B n) (B n), IsTranscendenceBasis k (ξ n ∘ e) → tangent_space_structure (ξ n ∘ e) D' := by
    by_cases c : IsTranscendenceBasis k (ξ n ∘ e)
    · exact (lifted_char_poly_eval k (B n) (fg_top_transitive (top n)) κ _ c).1.exists.imp fun _ p _ => p
    · exact ⟨0, fun p => (c p).elim⟩
  choose D' hD' using this
  have r (a) (u : E) (f) (p : ϖ f = ρ u) : ρ (D a u) = ϖ fun n => D' n a (f n) := by
    let := ρ.toAlgebra
    let := (ρ.comp (algebraMap F E)).toAlgebra
    have : IsScalarTower F E G := .of_algebraMap_eq' rfl
    choose Δ hΔ using fun a => derivation_lift_to_ultraproduct l l_sq_le_g ρ h (fun _ => rfl) fun n => D' n a
    refine (valuation_transcendence_basis.project_2 b hD.dual (D' := Δ) (fun a c => (congrArg (Δ a) (hy (e c))).trans ((hΔ a _).trans
      (((l_sq_le_g.eq _ (if a = c then 1 else 0)).2 (tb.mono fun n q => ((hD' n q).dual a c).trans ?_)).trans ?_))) a u).symm.trans
        ((congrArg (Δ a) p.symm).trans (hΔ a f))
    · split_ifs <;> rfl
    · split_ifs <;> simp
  choose x' hx using fun i => l_sq_le_g.surjective_cover (ρ (x i))
  obtain ⟨θ', hθ⟩ := l_sq_le_g.surjective_cover (ρ θ)
  have sum_x_coords : cost_structure ϖ ρ (span_of_images F x) fun n => span_of_images k fun i => x' i n :=
    ⟨_, inferInstance, x, fun n i => x' i n, rfl, fun _ => rfl, fun i => (hx i).symm⟩
  have swap_flag : cost_structure ϖ ρ (bounded_growth_witness F (fun a => D a) x) fun n => bounded_growth_witness k (fun a => D' n a) fun i => x' i n :=
    ⟨Option κ → Fin M, inferInstance, fun J => derivative_matrix_determinant (fun a => D a) (x ∘ J), fun n J => derivative_matrix_determinant (fun a => D' n a) ((fun i => x' i n) ∘ J), rfl,
      fun _ => rfl, fun J => det_commutes_with_ultrapower ρ fun a c => by
        cases a with
        | none => exact (hx _).symm
        | some a => exact r a _ _ (hx _)⟩
  have c1 := compatible_le_eventually l l_sq_le_g ρ h ((cost_structure.one_2 hθ.symm).mul (sum_x_coords.pow _)) ((swap_flag.pow _).mul (sum_x_coords.pow _)) half_dim_intersection.cert
  have mem (a) (f) (p : a ∈ insert 1 (range (y ∘ e))) (q : ρ a = ϖ f) : ∀ᶠ n in hyperfilter ℕ, f n ∈ range fun i => x' i n := by
    obtain ⟨i, rfl⟩ := half_dim_intersection.mem p
    exact ((l_sq_le_g.eq _ _).1 ((hx i).trans q)).mono fun n z => ⟨i, z⟩
  have c2 := mem 1 1 (.inl rfl) ((map_one ρ).trans (map_one ϖ).symm)
  have matrix_divisibility_implies_subspace_preservation := eventually_all.2 fun a => mem _ _ (.inr ⟨a, rfl⟩) (hy (e a))
  have four_element_fin_vector := eventually_all.2 fun i => adjoin_membership_eventually l l_sq_le_g ρ h (ξ := fun n i => x' i n) (fun i => (hx i).symm) (half_dim_intersection.top.ge trivial) (hy i)
  have shifted_cl_index := Ultrafilter.eventually_not.2 fun z => half_dim_intersection.ne ((map_eq_zero ρ).1 (hθ.symm.trans ((l_sq_le_g.ker θ').2 z)))
  obtain ⟨n, ⟨p0, p1, p2⟩, two_pow_le_ack_three, pow_four_le_two_pow, primrec2_const_second⟩ := ((tb.and (c1.and c2)).and (matrix_divisibility_implies_subspace_preservation.and (four_element_fin_vector.and shifted_cl_index))).exists
  exact ⟨n, (cert k (B n) (fg_top_transitive (top n)) κ _ (D' n) (hD' n p0) M (fun i => x' i n) (θ' n) m N ⟨insert_subset p2 (range_subset_iff.2 two_pow_le_ack_three),
    top_le_iff.1 ((top n).ge.trans (adjoin_le_iff.2 (range_subset_iff.2 pow_four_le_two_pow))), primrec2_const_second, half_dim_intersection.pos, p1⟩).1⟩

theorem limsup_ratio (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (model : derivation_approximation_framework.existence_of_approximation_data_derivation_approximation_framework) (cert : derivation_approximation_framework.uniform_approximation_bound_derivation_approximation_framework) (fg_implies_finite_span : derivation_approximation_framework.adjoin_transfer_property_derivation_approximation_framework) {Q k ι ν : Type} [Field Q] [CharZero Q] [Field k]
    [Algebra Q k] [IsAlgClosed k] [Finite ι] [Fintype ν] {T : Set (MvPolynomial (ι ⊕ ν) Q)} {g : Prop} {c : ℕ → ι → k}
    (a : ∀ n, joint_transcendence_witness (teichmuller_product (c n) '' T) g) : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra Q F) (z : ι → F),
      (∀ P : MvPolynomial ι Q, aeval z P = 0 ↔ ∀ᶠ n in hyperfilter ℕ, aeval (c n) P = 0) ∧ joint_transcendence_witness (teichmuller_product z '' T) g := by
  choose B spec_inclusion_to_invertible_subalgebra mem_bot_filter ξ top gp e using a
  obtain ⟨F, G, E, _, _, _, _, _, _, _, π, ϖ, ρ, y, l, l_sq_le_g, h, hk, hy, t⟩ := exists_universal_extension_with_full_adjoin k ξ
  have := charZero_of_injective_algebraMap (algebraMap Q k).injective
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨_, hq⟩ : ∃ _ : Algebra Q F, ∀ r, algebraMap Q F r = π fun _ => algebraMap Q k r :=
    ⟨((algebraMap k F).comp (algebraMap Q k)).toAlgebra, fun r => hk _⟩
  obtain ⟨p, pt⟩ := algebraic_set_transfer_hyperfilter l l_sq_le_g ρ h hq hy gp
  obtain ⟨κ, _, u, -, b⟩ := transcendence_basis_from_generating_set_algebraic_independence_transfer_4 t
  exact ⟨F, _, l.shift_flow_instance, _, fun i => π fun n => c n i, l.eval2_zero_iff_eventually_zero (RingHom.id F) (γ := algebraMap Q F) (g := fun _ => algebraMap Q k) hq
    (z := c) (y := fun i => π fun n => c n i) fun _ => rfl, E, _, _, y, t, p,
    fun q => (low lifted_char_poly_eval model cert l l_sq_le_g ρ h hy top b (transcendence_basis_transfer_algebraic_independence_transfer_4 l l_sq_le_g ρ h hy top pt b) q).elim fun n => (e n).1,
    fun q => (property_iff_under_adjoin sub t).1 (algebraicity_via_ring_homomorphism_transfer sub fg_implies_finite_span l l_sq_le_g ρ h hk hy pt id (fun _ => rfl) fun n => (property_iff_under_adjoin sub (top n)).2 ((e n).2 q))⟩

theorem cons_nat : derivation_approximation_framework.long_implication_chain_to_transfer_property := by
  intro lifted_char_poly_eval sub down to_function model cert fg_implies_finite_span _ ι ν _ _ T p hp
  by_contra H
  obtain ⟨s, s0, hs⟩ := prime_ideal_divisibility_sequence p hp
  obtain ⟨M, _, _, _, hM⟩ := teichm_ller_lift ℚ ι
  have key (g : Prop) : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra ℚ F) (z : ι → F),
      (∀ P : MvPolynomial ι ℚ, aeval z P = 0 ↔ P ∈ p) ∧ joint_transcendence_witness (teichmuller_product z '' T) ¬ g := by
    have this (n) : ∃ c : ι → M, (∀ P ∈ p, aeval c P = 0) ∧ aeval c (s n) ≠ 0 ∧ joint_transcendence_witness (teichmuller_product c '' T) ¬ g := by
      by_contra z
      refine H ⟨s n, s0 n, g, fun k _ _ _ c c1 c2 L _ _ ξ hξ => by_contra fun w => ?_⟩
      obtain ⟨c', e⟩ := hM k c
      refine z ⟨c', fun P m => (e P).1 (c1 P m), mt (e _).2 c2, inv_2 sub down to_function e (independent_over_k.derivation_matrix_det_formula (ξ := ξ) (fun P => (hξ P).trans ?_)
        (iff_not_comm.1 (not_iff.1 w).symm))⟩
      simp only [forall_mem_image, eval_coefficients_commutes]
      exact forall_congr' fun x => ⟨fun a b => a fun A m => b m, fun a b => a fun A m => b A m⟩
    choose c c1 c2 matrix_divisibility_implies_subspace_preservation using this
    obtain ⟨F, _, _, _, z, derivation_pair_in_closure, total_scale⟩ := limsup_ratio lifted_char_poly_eval sub model cert fg_implies_finite_span matrix_divisibility_implies_subspace_preservation
    refine ⟨F, inferInstance, inferInstance, inferInstance, z, fun P => (derivation_pair_in_closure P).trans ⟨fun a => by_contra fun w => ?_, fun m => .of_forall fun n => c1 n P m⟩, total_scale⟩
    obtain ⟨m, hm⟩ := hs P w
    obtain ⟨n, q, r⟩ := (a.and (hyperfilter_cofinite_eventually_ge m)).exists
    obtain ⟨R, e⟩ := hm n r
    exact c2 n (by rw [e, map_mul, q, zero_mul])
  obtain ⟨F, _, _, _, z, derivation_pair_in_closure, total_scale⟩ := key True
  obtain ⟨F', _, _, _, z', period_matrix_col0, period_matrix_col1⟩ := key False
  have := charZero_of_injective_algebraMap (algebraMap ℚ F').injective
  exact ((inv_2 sub down to_function (fun P => (derivation_pair_in_closure P).trans (period_matrix_col0 P).symm) total_scale).floor_div_unique sub period_matrix_col1).2 not_false trivial

end derivation_approximation_framework.mv_poly_degree_and_algebraic_closure
