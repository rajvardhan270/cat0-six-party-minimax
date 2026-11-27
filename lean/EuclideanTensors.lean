import EuclideanTensors.CATZeroSubadditivity
import EuclideanTensors.EuclideanPriceBridge

-- Axiom audit: `[T1-Unconditional]` theorems use strictly standard axioms
-- `[propext, Classical.choice, Quot.sound]`, and `[T3]` theorems depend ONLY
-- on the explicit `EuclideanPriceAxioms` parameter (no global `axiom`s).
#print axioms EuclideanTensors.realInnerCATZeroSpace
#print axioms EuclideanTensors.cat0_six_party_of_param
#print axioms EuclideanTensors.cat0_six_party_sharp
#print axioms EuclideanTensors.cat0_six_party_rat_one_third
#print axioms EuclideanTensors.cat0_six_party_opt_one
#print axioms EuclideanTensors.cat0_six_party_rat_one
#print axioms EuclideanTensors.euclidean_six_party_lower_bound
#print axioms EuclideanTensors.euclidean_six_party_lower_bound_one
#print axioms EuclideanTensors.euclidean_fin2_lower_bound
#print axioms EuclideanTensors.euclidean_fin2_lower_bound_one
#print axioms EuclideanTensors.cat0_four_party_unconstrained
#print axioms EuclideanTensors.four_party_packable_no_d_edges
#print axioms EuclideanTensors.euclidean_equilateral_fermat_torricelli
#print axioms EuclideanTensors.metric_equilateral_fermat_torricelli
#print axioms EuclideanTensors.t3_six_party_conversion_of_rat_param
#print axioms EuclideanTensors.t3_six_party_conversion_rat_one_third
#print axioms EuclideanTensors.t3_six_party_conversion_near_opt_one_third
#print axioms EuclideanTensors.t3_six_party_conversion_rat_one_standalone
