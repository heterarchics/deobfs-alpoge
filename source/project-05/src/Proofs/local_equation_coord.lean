module
public import Proofs.ideal_sheaf_height_bounds
public import Proofs.stalk_definedness_generic_point

noncomputable section

namespace bounded_height_framework.distance_completeness.coord_ratio_local_equation
open AlgebraicGeometry bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum Cardinal

variable {k : Type} [Field k] (V : V_structure k)

private def find_nonvanishing_coord_index (x : V.X) : Fin (V.M + 1) := (V.teichmuller_cover x).choose

private theorem chosen_coord_nonvanishing (x : V.X) : x ∈ (V.base_change_index (find_nonvanishing_coord_index V x)).1 :=
  (V.teichmuller_cover x).choose_spec

private theorem coord_ratio_relation {x : V.X} {a b : Fin (V.M + 1)} (ha : x ∈ (V.base_change_index a).1)
    (hb : x ∈ (V.base_change_index b).1) :
    proper_integral_group_object_etale_derivations_galois_spectrum.regular_and_invertible (V := vector_space_to_module V) x (V.coord a / V.coord b) := by
  refine ⟨div_ne_zero (V.elem_map_nonzero a) (V.elem_map_nonzero b), (V.mem_local_ring_iff_aeval b x).1 hb a, ?_⟩
  rw [inv_div]
  exact (V.mem_local_ring_iff_aeval a x).1 ha b

private def local_equation_def : (vector_space_to_module V).divisor_data where
  eqn x := V.coord 0 / V.coord (find_nonvanishing_coord_index V x)
  locally x := ⟨(V.base_change_index (find_nonvanishing_coord_index V x)).1, chosen_coord_nonvanishing V x, fun y hy => by
    rw [div_div_div_cancel_left' _ _ (V.elem_map_nonzero 0)]
    exact coord_ratio_relation V (chosen_coord_nonvanishing V y) hy⟩

private theorem local_equation_satisfies_property : coordinate_ratio_condition_valuation_wronskian_derivation_main V (local_equation_def V) := by
  intro b x hx
  change proper_integral_group_object_etale_derivations_galois_spectrum.regular_and_invertible (V := vector_space_to_module V) x
    (V.coord 0 / V.coord b / (V.coord 0 / V.coord (find_nonvanishing_coord_index V x)))
  rw [div_div_div_cancel_left' _ _ (V.elem_map_nonzero 0)]
  exact coord_ratio_relation V (chosen_coord_nonvanishing V x) hx

private theorem local_equation_eval_at_coord_ratio (i : Fin (V.M + 1)) :
    (local_equation_def V).periodic_function_structure 1 (V.coord i / V.coord 0) := by
  intro x
  change formally_rational_at_point x (V.coord i / V.coord 0 * (V.coord 0 / V.coord (find_nonvanishing_coord_index V x)) ^ 1)
  rw [pow_one, div_mul_div_cancel₀ (V.elem_map_nonzero 0)]
  exact (V.mem_local_ring_iff_aeval _ x).1 (chosen_coord_nonvanishing V x) i

private theorem generic_point_in_zero_chart : genericPoint V.X ∈ (V.base_change_index 0).1 :=
  (V.mem_local_ring_iff_aeval 0 _).2 fun _ => generic_point_defined_everywhere _

private theorem coord_ratios_algebraic (hS : germ_units) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun i => V.coord i / V.coord 0)) V.K := by
  refine ⟨fun f => ?_⟩
  obtain ⟨a, b, hab, hb, hba⟩ := hS k (vector_space_to_module V) (V.base_change_index 0) (genericPoint V.X) f
    (generic_point_in_zero_chart V) (generic_point_defined_everywhere f)
  have ha' := (V.formal_rationality_iff 0 a).1 fun y hy => (hab y hy).1
  have hb' := (V.formal_rationality_iff 0 b).1 fun y hy => (hab y hy).2
  refine ⟨Polynomial.C ⟨b, hb'⟩ * Polynomial.X - Polynomial.C ⟨a, ha'⟩, fun h => hb.1 ?_, ?_⟩
  · have h1 := congrArg (fun p => Polynomial.coeff p 1) h
    simpa using congrArg Subtype.val h1
  · simp [hba]

private theorem schanuel_main_existence [NumberField k] (hS : germ_units)
    (hA : variety_covering_property) : ∃ τ : Fin V.dim → V.K, AlgebraicIndependent k τ ∧
      ∀ l, ∃ i, τ l = V.coord i / V.coord 0 := by
  have := coord_ratios_algebraic V hS
  have : FaithfulSMul k V.K :=
    (faithfulSMul_iff_algebraMap_injective k V.K).2 (algebraMap k V.K).injective
  obtain ⟨t, height_one_spectrum_of_maximal, ht⟩ := exists_isTranscendenceBasis_subset (R := k)
    (Set.range fun i => V.coord i / V.coord 0)
  obtain ⟨q, s, 𝒜, -, -⟩ := hA k (vector_space_to_module V) Empty Empty.elim
  have hτ : AlgebraicIndependent k (𝒜.t 0 ∘ 𝒜.base) := 𝒜.independent.extendScalars k
  have hle : #(Fin V.dim) ≤ #t := hτ.cardinalMk_le_trdeg.trans_eq ht.cardinalMk_eq_trdeg.symm
  obtain ⟨e⟩ := Cardinal.le_def _ _ |>.1 hle
  refine ⟨fun l => (e l : V.K), ht.1.comp e e.injective, fun l => ?_⟩
  obtain ⟨i, hi⟩ := height_one_spectrum_of_maximal (e l).2
  exact ⟨i, hi.symm⟩

private theorem exists_smooth_point_coord_ratio_local_equation [NumberField k] (hS : germ_units) (hA : variety_covering_property) :
    ∃ σ, (local_equation_def V).auxiliary_sequence_condition 1 σ := by
  obtain ⟨τ, hτ, h_tendsto_4⟩ := schanuel_main_existence V hS hA
  refine ⟨Fin.cons (1 : V.K) τ, one_pos, by simp, fun l => ?_, ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) l
    · have h := local_equation_eval_at_coord_ratio V 0
      rwa [div_self (V.elem_map_nonzero 0)] at h
    · obtain ⟨i, hi⟩ := h_tendsto_4 j
      simpa [hi] using local_equation_eval_at_coord_ratio V i
  · convert hτ using 1
    funext l
    simp

end bounded_height_framework.distance_completeness.coord_ratio_local_equation

namespace bounded_height_framework.distance_completeness

public theorem main_result_valuation_wronskian_derivation_main_3 : coord_ratio_local_equation := by
  intro hS hA _ hB k _ _ V
  obtain ⟨σ, hσ⟩ := coord_ratio_local_equation.exists_smooth_point_coord_ratio_local_equation V hS hA
  exact ⟨coord_ratio_local_equation.local_equation_def V, coord_ratio_local_equation.local_equation_satisfies_property V,
    hB k (vector_space_to_module V) _ 1 σ hσ⟩

end bounded_height_framework.distance_completeness
