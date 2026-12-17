import Proofs.empty_placeholder_2
import Proofs.matrix_eigenvalue_map
import Proofs.commutant_lattice_characterization
import Proofs.galois_action_finiteness
import Proofs.lattice_basis_extension
import Proofs.galois_pullback_equivariance
import Proofs.morphism_linear_extension
import Proofs.period_map_compatibility
import Proofs.finite_index_full_lattice

open galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry sigma_decomposition_and_lattice Matrix Module
noncomputable section
namespace lattice_reindexing_linear_maps.galois_lattice_torsion

variable {K M : intermediate_field_Q_galois_stabilizer_arithmetic} {A B C : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : pair_of_rational_vectors (Fin g) →+ kz_exponential_property.main_structure_unitary_approximation_setup A}

def quadratic_energy_functional (Ω : Matrix (Fin g) (Fin g) ℂ) : Subalgebra ℚ (End ℚ (pair_of_rational_vectors (Fin g))) :=
  Subalgebra.centralizer ℚ {y | commutant_of_matrix Ω y}

theorem mem_centralizer_subalgebra_iff {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) {u} : u ∈ quadratic_energy_functional Ω ↔ linear_constraints Ω u := by
  exact ⟨fun k => commutant_characterization_sigma_decomposition_and_lattice h fun y c => (k y c).symm, fun k y c => (c u k).symm⟩

theorem abelian_module_periodicity_structure.lower_tail_sup (h : abelian_module_periodicity_structure A X π) {G : AddSubgroup (kz_exponential_property.main_structure_unitary_approximation_setup A)} [Finite G] : geometric_sum_divisibility.finite_index_full_lattice (G.comap π) := by
  obtain ⟨k, m, m₀, l⟩ := h.ker
  refine ⟨?_, fun a => ?_⟩
  · obtain ⟨-, b, -, hb⟩ := exists_integer_basis (n := Fin g)
    have c : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    refine (Submodule.fg_iff_addSubgroup_fg (AddSubgroup.toIntSubmodule (G.comap π))).1
      ((Submodule.fg_span (Set.finite_range fun i => (Nat.card G : ℚ)⁻¹ • b i)).of_le fun a p => ?_)
    choose z hz using hb (Nat.card G • a) (k (by
      rw [AddMonoidHom.mem_ker, map_nsmul]
      exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨π a, p⟩ : G)))))
    rw [← inv_smul_smul₀ c a, Nat.cast_smul_eq_nsmul, ← b.sum_repr (_ • a), Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [hz, smul_comm, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨n, n₀, q⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    refine ⟨n * m, mul_ne_zero n₀ m₀, ?_⟩
    rw [AddSubgroup.mem_comap, mul_nsmul, l _ q]
    exact zero_mem G

def equiv_action_pred (π : pair_of_rational_vectors (Fin g) →+ kz_exponential_property.main_structure_unitary_approximation_setup A) (σ : stabilizer_of_intermediate_field K) (u u' : End ℚ (pair_of_rational_vectors (Fin g))) (N : ℕ) : Prop :=
  ∀ a a', σ • π a = π a' → σ • π (N • u a) = π (N • u' a')

section
variable {σ τ : stabilizer_of_intermediate_field K} {u u' u'' v v' : End ℚ (pair_of_rational_vectors (Fin g))} {N N' : ℕ}

theorem equiv_action_pred.left (h : equiv_action_pred π σ u u' N) (n : ℕ) : equiv_action_pred π σ u u' (N * n) := fun a a' e => by
  rw [mul_nsmul, mul_nsmul, map_nsmul, map_nsmul π n, smul_comm, h a a' e]

theorem equiv_action_pred.right (h : equiv_action_pred π σ u u' N) (n : ℕ) : equiv_action_pred π σ u u' (n * N) := mul_comm N n ▸ h.left n

theorem equiv_action_pred.add (h : equiv_action_pred π σ u u' N) (k : equiv_action_pred π σ v v' N) : equiv_action_pred π σ (u + v) (u' + v') N := fun a a' e => by
  simp only [LinearMap.add_apply, map_add, smul_add, h a a' e, k a a' e]

theorem equiv_action_pred.mul (h : equiv_action_pred π σ u u' N) (k : equiv_action_pred π σ v v' N') : equiv_action_pred π σ (u * v) (u' * v') (N' * N) :=
  fun a a' e => by simpa only [End.mul_apply, mul_nsmul, map_nsmul u, map_nsmul u'] using h _ _ (k a a' e)

theorem abelian_module_periodicity_structure.galois_action_surjective_on_pi (h : abelian_module_periodicity_structure A X π) (σ : stabilizer_of_intermediate_field K) (a : pair_of_rational_vectors (Fin g)) : ∃ a', σ • π a = π a' := by
  obtain ⟨m, m₀, k⟩ := (h.lower_tail_sup (G := ⊥)).full a
  refine (h.surjective_cover _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀.bot_lt, ?_⟩)).imp fun _ => Eq.symm
  rw [smul_comm, ← map_nsmul, show π (m • a) = 0 from k, smul_zero]

theorem abelian_module_periodicity_structure.equiv_action_pred_trans (h : abelian_module_periodicity_structure A X π) (p : equiv_action_pred π σ u u' N) (q : equiv_action_pred π τ u' u'' N) : equiv_action_pred π (τ * σ) u u'' N :=
  fun a a' e => by
    obtain ⟨b, f⟩ := h.galois_action_surjective_on_pi σ a
    rw [mul_smul, p a b f, q b a' (by rw [← f, ← mul_smul, e])]

theorem abelian_module_periodicity_structure.equiv_action_pred_unique (h : abelian_module_periodicity_structure A X π) (n : N ≠ 0) (n' : N' ≠ 0) (p : equiv_action_pred π σ u u' N) (q : equiv_action_pred π σ u u'' N') :
    u' = u'' := by
  have k (a) : (N * N') • (u' - u'') a ∈ integer_lattice_vanishing_ideal_cone_geometry (Fin g) := h.ker.1 (by
    obtain ⟨b, f⟩ := h.galois_action_surjective_on_pi σ⁻¹ a
    have f : σ • π b = π a := by rw [← f, smul_inv_smul]
    rw [AddMonoidHom.mem_ker, LinearMap.sub_apply, nsmul_sub, map_sub, ← p.left N' b a f, q.right N b a f,
      sub_self])
  obtain ⟨-, b, -, hb⟩ := exists_integer_basis (n := Fin g)
  refine sub_eq_zero.1 (LinearMap.ext fun a => b.ext_elem fun i => by_contra fun z => ?_)
  rw [LinearMap.zero_apply, map_zero, Finsupp.zero_apply] at z
  obtain ⟨w, e⟩ := hb _ (k ((2 * (N * N' : ℕ) * b.repr ((u' - u'') a) i : ℚ)⁻¹ • a)) i
  have c : ((N * N' : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero n n')
  rw [map_nsmul, map_smul (u' - u''), map_smul b.repr, Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul] at e
  have : (2 * w : ℚ) = 1 := by
    rw [← e]
    field_simp
  have : 2 * w = 1 := by exact_mod_cast this
  omega

theorem abelian_module_periodicity_structure.annihilator_exists (h : abelian_module_periodicity_structure A X π) (u : End ℚ (pair_of_rational_vectors (Fin g))) : ∃ N : ℕ, N ≠ 0 ∧ ∀ a, π a = 0 → π (N • u a) = 0 := by
  obtain ⟨k, m, m₀, l⟩ := h.ker
  obtain ⟨n, n₀, q⟩ := norm_le_one_clears_denominator u
  exact ⟨n * m, mul_ne_zero n₀ m₀, fun a e => by rw [mul_nsmul, l _ (q a (k e))]⟩

theorem abelian_module_periodicity_structure.centralizer_galois_action_existence (h : abelian_module_periodicity_structure A X π) (l : u ∈ quadratic_energy_functional X.Ω) (n : N ≠ 0) (k : ∀ a, π a = 0 → π (N • u a) = 0) :
    (∀ σ, ∃ u' ∈ quadratic_energy_functional X.Ω, equiv_action_pred π σ u u' N) ∧ ∃ S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ σ : stabilizer_of_intermediate_field K, (∀ z ∈ S, σ.1 z = z) →
      equiv_action_pred π σ u u N := by
  obtain ⟨φ, p, q⟩ := h.morphism_extension_along_linear_map h (ψ := N • u) ((mem_centralizer_subalgebra_iff X.half_dim_intersection.sg).1 (nsmul_mem l N)) k
  refine ⟨fun σ => ?_, (galois_pullback_actions.equivariant_map_finite_stabilizer p).imp fun S r σ f a a' e => ?_⟩
  · obtain ⟨ψ, r, t⟩ := h.linear_2 h (galois_pullback_actions.galois_equivariance_of_morphism p σ)
    refine ⟨(N : ℚ)⁻¹ • ψ, (quadratic_energy_functional X.Ω).smul_mem ((mem_centralizer_subalgebra_iff X.half_dim_intersection.sg).2 r) _, fun a a' e => ?_⟩
    rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ N (_ • _), smul_inv_smul₀ (Nat.cast_ne_zero.2 n), ← t,
      ← e]
    change _ = σ • φ (σ⁻¹ • σ • π a)
    rw [inv_smul_smul, q]
    rfl
  · change σ • π ((N • u) a) = π ((N • u) a')
    rw [← q, ← q, ← e, r σ f]

end

theorem abelian_module_periodicity_structure.base_tag_true (h : abelian_module_periodicity_structure A X π) : ∃ α : stabilizer_of_intermediate_field K →* (quadratic_energy_functional X.Ω ≃ₐ[ℚ] quadratic_energy_functional X.Ω), Finite α.range ∧
    ∀ σ (u : quadratic_energy_functional X.Ω), (∀ a, π a = 0 → π (u.1 a) = 0) →
      ∀ a a', σ • π a = π a' → σ • π (u.1 a) = π ((α σ u).1 a') := by
  choose N n k using fun u : quadratic_energy_functional X.Ω => h.annihilator_exists u.1
  choose f m r using fun σ (u : quadratic_energy_functional X.Ω) => (h.centralizer_galois_action_existence u.2 (n u) (k u)).1 σ
  have eq {σ} {u u' : quadratic_energy_functional X.Ω} {N'} (n' : N' ≠ 0) (p : equiv_action_pred π σ u.1 u'.1 N') : (⟨f σ u, m σ u⟩ : quadratic_energy_functional X.Ω) = u' :=
    Subtype.ext (h.equiv_action_pred_unique (n u) n' (r σ u) p)
  let F (σ) : quadratic_energy_functional X.Ω →+* quadratic_energy_functional X.Ω :=
    { toFun := fun u => ⟨f σ u, m σ u⟩
      map_one' := eq one_ne_zero fun a a' e => by simpa using e
      map_zero' := eq one_ne_zero fun a a' _ => by simp
      map_mul' := fun u v => eq (mul_ne_zero (n v) (n u)) ((r σ u).mul (r σ v))
      map_add' := fun u v => eq (mul_ne_zero (n u) (n v)) (((r σ u).left _).add ((r σ v).right _)) }
  let F' : stabilizer_of_intermediate_field K →* quadratic_energy_functional X.Ω →ₐ[ℚ] quadratic_energy_functional X.Ω :=
    { toFun := fun σ => (F σ).toRatAlgHom
      map_one' := AlgHom.ext fun u => eq (n u) fun a a' e => by
        have := k u (a - a') (by rw [map_sub, ← e, one_smul, sub_self])
        rwa [map_sub, nsmul_sub, map_sub, sub_eq_zero, ← one_smul (stabilizer_of_intermediate_field K) (π _)] at this
      map_mul' := fun σ τ => AlgHom.ext fun u => eq (mul_ne_zero (n u) (n (F τ u)))
        (h.equiv_action_pred_trans ((r τ u).left _) ((r σ (F τ u)).right _)) }
  let α := (AlgEquiv.algHomUnitsEquiv ℚ (quadratic_energy_functional X.Ω)).toMonoidHom.comp F'.toHomUnits
  refine ⟨α, ?_, fun σ u i a a' e => ?_⟩
  · classical
    let b := Module.finBasis ℚ (quadratic_energy_functional X.Ω)
    choose S hS using fun i => (h.centralizer_galois_action_existence (b i).2 (n _) (k _)).2
    let T := Finset.univ.biUnion S
    let ρ (σ : stabilizer_of_intermediate_field K) (z : T) : algebraic_closure_Q_galois_stabilizer_arithmetic := σ.1 z
    have amf_construction : Function.FactorsThrough α ρ := fun σ τ e => by
      rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
      refine AlgEquiv.toLinearMap_injective (b.ext fun i => eq (n _) (hS i _ fun z p => ?_))
      exact σ.1.symm_apply_eq.2 (congrFun e ⟨z, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, p⟩⟩).symm
    refine (((Set.Finite.pi' fun z : T => galois_orbit_finiteness_2.W.galois_orbit_finiteness_3.galois_action_range_is_finite (K := K) z).image (Function.extend ρ α 1)).subset ?_).to_subtype
    rintro _ ⟨σ, rfl⟩
    exact ⟨ρ σ, fun z => ⟨σ, rfl⟩, amf_construction.extend_apply _ σ⟩
  · obtain ⟨u', p, q⟩ := (h.centralizer_galois_action_existence (N := 1) u.2 one_ne_zero (by simpa using i)).1 σ
    rw [show α σ u = ⟨u', p⟩ from eq one_ne_zero q]
    simpa using q a a' e

end lattice_reindexing_linear_maps.galois_lattice_torsion

end
