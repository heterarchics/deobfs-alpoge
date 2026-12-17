import Proofs.valuation_comap_wronskian
import Proofs.weighted_approximation_bounds_2

set_option autoImplicit false
noncomputable section
namespace valuation_height_framework.valuation_comap_wronskian_bounds
open IntermediateField reduction_valuation_roth derivation_approximation_framework GT Set transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J
open Fintype (card)

theorem main_result (deriv_vanishing : valuation_height_framework.derivation_vanishing_property_valuation_height_framework) (valuation_bounded_approximation_from_factorization : valuation_height_framework.valuation_bounded_approximation_property) (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (div_valuation_eq_one : derivation_approximation_framework.derivation_valuation_dichotomy_derivation_approximation_framework) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) : valuation_height_framework.transcendence_basis_derivation_transfer := by
  intro Ω R _ _ _ _ ι _ J x hx r_log_bound _ _ _ q t n y D _ tb co _
  refine ⟨fun I I' L L' _ _ _ _ _ e' e α O _ => ?_, ?_, deriv_vanishing Ω R ι J x hx r_log_bound n y D co, fun m m0 r g hg => ?_⟩
  · refine congrArg (fun P : Prop => @ite ℕ P (Classical.propDecidable P) 1 0) (propext ⟨fun h i => ?_, fun h i => ?_⟩)
    · obtain ⟨i, rfl⟩ := e.surjective i
      exact (valuation_comap_iff_composed (α : L →+* L') O J (e' (e i) ∘ x)).2 (h i)
    · exact (valuation_comap_iff_composed (α : L →+* L') O J (e' (e i) ∘ x)).1 (h (e i))
  · obtain ⟨j, hj, x0⟩ := hx
    refine ⟨_, (fun i => x i / x j) ∘ (Fintype.equivFin ι).symm, fun O _ h => ?_⟩
    have o : exists_nonvanishing_homogeneous J O.valuation x := ⟨j, hj, fun i => (top_le_preimage_iff_mem O x0).2 (by simpa using h (Fintype.equivFin ι i))⟩
    exact if_pos fun _ => o
  choose U T h using fun i => valuation_bounded_approximation_from_factorization Ω R n y D co ι J x hx m m0 (g i) (hg i).1 (hg i).2
  obtain ⟨l, b, -, hb⟩ := ((finite_range t).union (finite_iUnion fun i => (T i).finite_toSet)).fin_param
  refine ⟨l, b, fun I _ _ => ⟨card I + card (Fin q) * m + m, fun L _ _ _ _ e _ K D' G_composition O o π p => ?_⟩⟩
  obtain ⟨β, -, -, hβ⟩ := height_attained (algebraMap Ω L ∘ b) O
  have H1 := height_one_le_derivation_approximation_framework (algebraMap Ω L ∘ b) O
  have hc : ∀ c ∈ range t ∪ ⋃ i, (T i : Set Ω), O.valuation (algebraMap Ω L c) ≤ derivation_approximation_framework.ht (algebraMap Ω L ∘ b) O := fun c hc => by
    obtain ⟨i, rfl⟩ := hb.ge hc
    exact valuation_le_height (algebraMap Ω L ∘ b) O i
  have hT : ∀ i, ∀ c ∈ T i, O.valuation (algebraMap Ω L c) ≤ derivation_approximation_framework.ht (algebraMap Ω L ∘ b) O := fun i c m => hc c (.inr (mem_iUnion.2 ⟨i, m⟩))
  choose u _ hu hu' using fun i => h (K i) (O.comap (e i : R →+* L))
  have dg : (Matrix.of fun a b => D' (.inl a) (algebraMap Ω L (t b))) = 1 := by
    ext a b
    exact (G_composition.dual (.inl a) (.inl b)).trans (by simp [Matrix.one_apply])
  have trace_ball := (derivation_approximation_framework.option_matrix_weighted_approximation.transport_object tb co.G_composition e G_composition.dual).2.2 t u
  rw [dg, Matrix.det_one, one_mul] at trace_ball
  obtain ⟨a, a'⟩ := index_type_constructor main_result_6_2 div_valuation_eq_one valuation_extension_property_instance G_composition o p (m := m) (algebraMap Ω L ∘ t) (fun i b => e i (u i b)) (fun i => e i (wronskian_2x2 D (u i))) (fun i => e i (g (K i))) trace_ball
    (fun a => ⟨(map_ne_zero _).2 (tb.1.ne_zero a), hc _ (.inl ⟨a, rfl⟩)⟩) fun i => by
      have r := sqrt_eight_lambda_eta (e i) O H1 (hT _) (hu i)
      rwa [det_valuation, map_div₀, map_prod] at r
  refine computable_binary_composition_computable_function_closure_5 p hβ H1 a fun h1 off => a' h1 fun i c => valuation_comap_unit_preserved (e i : R →+* L) O (hu' i (fun c m => ?_) ((valuation_comap_iff_composed _ O J x).2 (off i)) c)
  exact (O.valuation_le_one_iff _).1 ((congrArg O.valuation ((e i).commutes c)).trans_le ((hT _ c m).trans_eq h1))
end valuation_height_framework.valuation_comap_wronskian_bounds
